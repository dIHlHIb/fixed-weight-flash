"""Rebuild the three example circuits from the paper and JSON data alone.

Uses no JavaScript. Run with Python 3.10 or newer, assertions enabled.
"""
from collections import Counter
from itertools import pairwise
from pathlib import Path
import json
import math


def tiles(initial, z):
    """Make a table indexed by base, then by label."""
    for t in range(z+1):
        b = initial.copy()
        b[0] -= t
        b[1] += t
        assert sum(b) % (len(b)+2) == 0
        sites = [tuple(b)]
        for i in [*range(len(b)), 0]:
            b[i] += 1
            sites.append(tuple(b))
        yield sites


def row(data, entry, H, floor, budget):
    initial, d, z, exit_height = data
    table = list(tiles(initial, z))
    # Return to the first base. The point at H belongs to the main pass.
    for x in range(entry, H + (d != 0), -1):
        for site in table[d][1:]:
            yield site+(x,)
    for t in range(d, 0, -1):
        yield table[t][1]+(H+1,)
        for site in table[t-1][2:]:
            yield site+(H+1,)
        if t > 1:
            yield table[t-1][-1]+(H+2,)

    for lane in table:
        base = lane[0]
        low = max(floor, base[-1]+1)
        amount = min(H-low-1, budget[0])
        assert amount >= 0
        budget[0] -= amount
        low += amount
        for x in range(H, low, -1):
            for site in (lane[1:-1] if x == low+1 else lane[1:]):
                yield site+(x,)
        for x in range(low, H+1):
            yield base+(x,)
    for x in range(H+1, exit_height+1):
        yield table[z][0]+(x,)


def circuit(case, links, amount=0):
    n, w, H, rows = (case[k] for k in ('n', 'w', 'H', 'rows'))
    assert len(rows) == len(links)
    budget = [amount]
    points = []
    for i, data in enumerate(rows):
        points.extend(row(data, rows[i-1][-1], H, (w-1)*n//w+1, budget))
        points.extend(map(tuple, links[i]))
    assert budget == [0]
    return points


def analyze(n, w, points):
    assert len(set(points)) == len(points) > 1
    anchors = []
    shift = 0
    for a, b in pairwise(points+[points[0]]):
        assert len(a) == w-1 and list(a) == sorted(set(a)) and a[-1] < n
        assert all(type(x) is int and w*x > n*i for i,x in enumerate(a, 1))
        anchors.append(shift)
        delta = [q-p for p,q in zip(a,b)]
        if delta == [-1]*(w-1):
            shift += 1
        else:
            assert sorted(delta) == [0]*(w-2)+[1]
    assert shift*w == len(points)
    return shift, anchors


def physical(n, w, points, shift, anchors):
    for j in range(n):
        for a, p in zip(anchors, points):
            yield sum(1 << ((x+a+j*shift) % n) for x in (0,)+p)


def verify(n, w, words):
    """Directly check the bits, counting the wrap edge in the same loop."""
    seen = set()
    counts = Counter()
    for word in words:
        assert 0 < word < 1 << n and word.bit_count() == w
        assert word not in seen
        seen.add(word)
        if len(seen) == 1:
            first = word
        else:
            counts[move(n, prev, word)] += 1
        prev = word
    counts[move(n, prev, first)] += 1
    assert len(counts) == n and set(counts.values()) == {len(seen)//n}
    return len(seen)


def move(n, a, b):
    lost = a & ~b
    assert lost.bit_count() == 1
    assert (b & ~a) == (lost << 1 if lost < 1 << (n-1) else 1)
    return lost.bit_length()-1


def examine(case, plan):
    n, w = case['n'], case['w']
    full = circuit(case, plan['links'])
    old_shift, _ = analyze(n, w, full)
    amount = (old_shift-1) % n
    assert amount == plan['removed']
    actual = circuit(case, plan['links'], amount)
    shift, anchors = analyze(n, w, actual)
    assert shift == old_shift-amount and shift % n == 1
    if (n, w) == (64, 4):
        # Two crossings on the first row in the worked example of Section 4.
        i = actual.index((19,34,55))
        assert actual[i:i+4] == [(19,34,55), (20,34,55), (21,34,55), (20,33,54)]
        j = actual.index((19,33,54))
        assert j > i+3 and actual[j+1] == (19,34,54)
    size = verify(n, w, physical(n, w, actual, shift, anchors))
    assert size == case['expected'] == n*len(actual)
    print(f'{n=} {w=} shifts={old_shift}->{shift} P={len(actual)} '
          f'{size=} layer={math.comb(n,w)}')


def controls():
    # A proper prefix of a valid cycle has legal internal steps but cannot close.
    ring = [(1 << j) | (1 << ((j+gap) % 6)) for j in range(6) for gap in (1,2)]
    assert verify(6, 2, ring) == 12
    for broken in (ring[:-1], [5,3], [3,5,3], [3,65], [3,7]):
        try:
            verify(6, 2, broken)
        except AssertionError:
            continue
        raise AssertionError('accepted a damaged list')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE')
    controls()
    root = Path(__file__).parent
    cases, plans = [json.loads((root/name).read_text(encoding='utf8'))
                    for name in ('examples.json', 'plans.json')]
    assert len(cases) == len(plans) == 3
    for case, plan in zip(cases, plans):
        examine(case, plan)
