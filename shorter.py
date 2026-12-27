"""Finite check of the shorter construction of Section 10 of the paper (the one verified in Lean).

Builds the code for small lengths directly from the formulas and checks the physical words:
distinct, right weight, each step one push 10 -> 01 including the closing step, equal source counts,
all rotations present. At (w,n) = (5,104) and (4,216) only one round is checked. Its words must
lie in distinct rotation classes of full size, and it must end one cell further on.
Usage: python3 shorter.py
"""
from itertools import product
from math import comb


def build(w, n, rounds):
    r = w - 2

    def gap(b, m):
        return b[0] >= m and all(b[i + 1] - b[i] >= m for i in range(r - 1)) and b[-1] + 2 * m <= n + 3

    def eps(j):
        return tuple(1 + (i == 0) + (i == j) for i in range(r))

    def up(b, j):
        return tuple(x + y for x, y in zip(b, eps(j)))

    def dn(b, j):
        return tuple(x - y for x, y in zip(b, eps(j)))

    region = {b for b in product(range(n), repeat=r) if sum(b) % w == 0 and gap(b, 3 * w)}
    inner = [b for b in region if gap(b, 3 * w + 6)]
    root = min(inner or region, key=lambda b: (sum(b), b))      # as in the proof
    tiles, todo, edges = [root], [root], set()
    seen = {root}
    while todo:                                   # tree of tiles
        t = todo.pop()
        for j in range(r):
            for v, e in ((up(t, j), (t, j)), (dn(t, j), (dn(t, j), j))):
                if v in region and v not in seen:
                    seen.add(v); tiles.append(v); todo.append(v); edges.add(e)
    bottom = {t: max(z for z in range(1, n) if gap(t, z + 3)) for t in tiles}

    def succ(p):                                  # (tile, label, depth); label r+1 goes up
        t, l, z = p
        if l == r + 1:
            if z == 1:
                return (t, 0, 1)
            if z % 3 == 2 and z // 3 < r and (dn(t, z // 3), z // 3) in edges:
                return (dn(t, z // 3), 1, z + 1)
            return (t, l, z - 1)
        if l == r:
            if z % 3 == 1 and (t, z // 3) in edges:
                return (up(t, z // 3), r + 1, z)
            return (t, 0, z + 1)
        if l == r - 1 and z == bottom[t]:
            return (t, r + 1, z + 1)
        return (t, l + 1, z)

    def cycle():
        p = start = (root, r + 1, 1)
        out = []
        while True:
            out.append(p)
            p = succ(p)
            if p == start:
                return out

    assert set(inner) <= seen                     # the tree reaches all inner tiles
    s = len(cycle()) // w
    d = (s - 1) % n
    if d > len(tiles):
        return None
    for t in tiles[:d]:
        bottom[t] -= 1
    c = cycle()
    assert len(c) == w * (s - d) and (s - d) % n == 1

    def tokens(p):
        t, l, z = p
        if l == r + 1:
            y = [t[i] - (i == 0) for i in range(r)]
        else:
            q = z // 3 - 1 if z % 3 == 0 and z // 3 - 1 < r else 1
            y = [t[i] + ((i - q) % r < l) for i in range(r)]
        return [0] + y + [n - z]

    words, a = [], 0
    for _ in range(rounds):
        for i, p in enumerate(c):
            words.append(frozenset((a + x) % n for x in tokens(p)))
            a += c[(i + 1) % len(c)][2] == p[2] + 1      # the anchor moves when the depth grows
    words.append(frozenset((a + x) % n for x in tokens(c[0])))      # the word after the last round
    return words, len(tiles)


def check(words, w, n):
    assert words.pop() == words[0]
    assert len(set(words)) == len(words) and all(len(x) == w for x in words)
    src = [0] * n
    for x, y in zip(words, words[1:] + words[:1]):
        (s,), (t,) = x - y, y - x
        assert t == (s + 1) % n
        src[s] += 1
    assert set(src) == {len(words) // n} and len(words) % n == 0
    all_words = set(words)
    assert all(frozenset((c + 1) % n for c in x) in all_words for x in words)


def check_round(words, w, n):
    """Check the directed lift using physical supports and cyclic gap strings.

    For lengths covered by the theorem, also count every orbit required by the
    gap guarantee of Section 10. With minimum gap z fixed, the other w-1 gaps
    each start at z+7. Distribute the remaining distance in order among them.
    The unique minimum gives a canonical starting point for this count.
    """
    assert all(len(x) == w and all(0 <= i < n for i in x) for x in words)
    for x, y in zip(words, words[1:]):
        (s,), (t,) = x - y, y - x
        assert len(x) == w and t == (s + 1) % n
    assert words.pop() == frozenset((c + 1) % n for c in words[0])
    classes = set()
    covered = 0
    for x in words:
        v = sorted(x)
        gaps = [(v[(i + 1) % w] - v[i]) % n for i in range(w)]
        turns = [tuple(gaps[i:] + gaps[:i]) for i in range(w)]
        assert len(set(turns)) == w                     # n different rotations
        classes.add(min(turns))
        first, second = sorted(gaps)[:2]
        covered += first > 3*w and second >= first + 7
    assert len(classes) == len(words)
    if n >= 10*w*w + 14*w:
        required = sum(comb(n-w*z-7*(w-1)+w-2, w-2)
                       for z in range(3*w+1, (n-7*(w-1))//w+1))
        assert required > 0 and covered == required
        print(f"w={w} n={n}: all {covered} required gap classes covered")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE")
    for n in (60, 75, 90):
        words, tiles = build(4, n, n)
        check(words, 4, n)
        print(f"w=4 n={n}: tiles {tiles}, words {len(words)} of {comb(n, 4)}, ok")
    for w, n in [(5, 104), (4, 216)]:
        words, tiles = build(w, n, 1)
        check_round(words, w, n)
        print(f"w={w} n={n}: tiles {tiles}, one round {len(words)}, "
              f"lifted size {n * len(words)} of {comb(n,w)}, ok")
