# Fixed-weight cyclic Gray codes for local rank modulation

Local rank modulation is a proposed way to store data in flash memory, where a state is a circular binary word and an update replaces one "10" by "01". For **each fixed weight $w\ge 4$ and every sufficiently large length $n$**, we construct one directed cycle through a $1-O_w(1/n)$ fraction of all words of length $n$ with exactly $w$ ones. Every step, including the last one back to the start, moves a single 1 forward by one cell into an empty cell. The construction works even when $n$ and $w$ share factors. It includes every rotation of each word it visits.

**dIHlHIb** · [Paper](paper.pdf) · [TeX](paper.tex) · [Verification notes](STATUS.md)

**Prior work.** [En Gad, Langberg, Schwartz and Bruck](https://doi.org/10.1109/TIT.2011.2162570) obtain asymptotic efficiency one for a family at weight three and discuss the missing higher-weight construction in [§VI of the manuscript](https://www.paradise.caltech.edu/papers/etr105.pdf#page=11). Their high-rate codes have growing weight. [Horovitz and Etzion](https://arxiv.org/pdf/1404.5021#page=5) report an upper bound of $2n$ at weight two and ask about exact optimality above two. In graph terminology the result here is a long simple cycle in the $w$-token digraph of the directed $n$-cycle. The [general lower bound on circumference of Fernandes et al.](https://arxiv.org/pdf/2410.20189#page=14) guarantees a cycle of length at least $n(n-w)$ for fixed $w\ge 4$ and large $n$.

**Proof scope.** [Lean](lean/README.md) verifies the existence and size theorem via the shorter construction in §10. The sharper gap count in §10, the other construction in §§2–7 and its rank and unrank index in §8 are paper proofs. The programs are separate implementations.

AI systems wrote the proofs, code and text. Independent AI reviews re-derived the arguments. No human expert or journal has reviewed this work. The literature search cannot establish priority.

## What the bound guarantees

Write $N=\binom nw$. For $w\ge4$ and $n\ge10w^2+14w$, [`Flash.main`](lean/Flash/Main.lean) gives a nonempty list $G$ of distinct words and a list of push sources with

$$N\le |G|+10w n^{w-1},\qquad |G|\le N.$$

In [the definitions](lean/Flash/Statement.lean), the destination is $(j+1)\bmod n$ and the next word is indexed modulo $|G|$. Both bits must have the right values before the push. All remaining bits stay fixed. Each cell is the source of exactly $|G|/n$ pushes by conservation. In particular $|G|\ge n$.

At weight four the construction threshold is 216. The displayed loss bound alone gives no positive lower bound there. It first becomes positive at 966, where it guarantees at least 427,455 words. At 10,000 the guarantee exceeds 90%. See [the Lean examples](lean/Flash/Examples.lean). For every fixed weight the formal relative loss bound is $10w\,2^w w!/n$.

**A sharper count on paper.** The construction covers every word whose shortest circular gap exceeds $3w$ and whose other gaps are at least seven larger. Counting these gives a positive guarantee at every admissible length. At weight four and length 216 it gives at least **28,291,680 of 88,201,170 words**. The same argument bounds the relative loss by $(w-1)(3w^2+7(w-1))/(n-1)$. The count and this refinement are outside the formal proof.

## Two ways to build the cycle

In §10 the token following a uniquely shortest gap serves as the origin. A tiling groups the other coordinates into small loops. Two moves join neighboring loops, so a spanning tree joins the whole region. Shortening selected loops makes one circuit advance the origin by exactly one cell modulo $n$. Repeating it $n$ times gives the physical cycle.

The row construction in §§2–7 has much larger constants. It supports rank and unrank on sorted supports in $O_w(\log n)$ word operations after preprocessing, with $O_w(n^{w-3})$ words of storage. [Earlier ranking work](https://epub.vgu.edu.vn/handle/dlibvgu/1859) treats weights two and three. See also the [conference paper](https://ieeexplore.ieee.org/document/10818367/). The Lean theorem `paper_constants` derives the weaker size guarantee from the shorter proof. It does not verify the index.

## Reproduce

From the package directory run

```sh
sh check.sh
```

Use a POSIX shell, Python 3.10 or later, Node.js 18 or later and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) on the path. The checks run offline with standard libraries only. For the proof alone run `sh lean/build.sh`. Set `LEAN` to the absolute path of the executable if needed. The proof script checks the version, compiles into a fresh temporary directory one module at a time and checks the printed dependencies against `propext`, `Classical.choice` and `Quot.sound`.

Run `node check.js` for the row examples alone. The test rebuilds the examples, compares saved joins, verifies every physical word and move, cross-checks the compact index at every position, and runs negative controls. The independent cycle checker accepts only the length, weight, size and a function returning occupied positions. It uses no internal geometry or equivalence of rotations.

| Cells | Weight | Rows | Representative circuit | Distinct words | Moves per cell |
|---:|---:|---:|---:|---:|---:|
| 64 | 4 | 13 | 2,820 | 180,480 | 2,820 |
| 70 | 5 | 7 | 1,055 | 73,850 | 1,055 |
| 90 | 6 | 2 | 546 | 49,140 | 546 |

For a separate implementation, run `python3 independent.py` with Python 3.10 or later and assertions enabled. It reads the two JSON files, rebuilds the rows, checks the saved joins in context, recomputes the adjustment and tests the lifted cycles as bit masks. It uses no JavaScript.

`python3 shorter.py` builds the construction of Section 10 at n = 60, 75, 90 for w = 4 and checks every physical word, then checks one round at $(w,n)=(5,104)$ and $(4,216)$. For these two it verifies full, disjoint rotation classes and the final move to a one-cell shift of the start. At 216 the circuit has 325,732 distinct rotation classes, including all 130,980 required by the gap criterion. The full lift would have 70,358,112 words. The test avoids storing that lift.

## Using the index

The second example works with 70 cells and five ones. Ranks and cell numbers start at zero. A word is a strictly increasing array of the occupied cell numbers.

```js
const {compact} = require('./index.js')
const code = compact(require('./examples.json')[1], require('./plans.json')[1])
const a = code.at(123)
const b = code.at(124)
const source = a.find(i => !b.includes(i))
console.log(a, b, source, code.rank(b))  // the last value is 124
```

Use ranks from 0 through `code.size - 1`, wrapping to 0 for the next update. The destination is `(source + 1) % 70`. The decoder returns −1 for words outside the code. Only the index and the two small JSON files are needed to look up states. The index stores row descriptors and short joins. The reference generator in [construct.js](construct.js) materializes one representative circuit for the cross-check.

### Example data format

Each entry in [examples.json](examples.json) specifies n, w, the common height H, the expected size, and rows in traversal order. A row contains four items.

1. The initial base vector, whose second entry is A.
2. The relative entrance offset D − A.
3. The relative exit offset Z − A.
4. The outgoing height, also used for the next row's entrance.

[plans.json](plans.json) lists the internal points of each join and the number of levels removed. For the examples the generator spends available slack in base order. The index also supports the proof's one-level-per-base rule with `single: true` in a plan that has sufficient slack at each base. Join interiors exclude the row endpoints. All example sizes and arithmetic fit exact JavaScript integers.

## Limits

The examples use smaller margins and direct routing checks. They cover about 28.4%, 0.610% and 0.00789% of their layers. The row generator takes rows as input and has a bounded search budget. The asymptotic theorem does not settle exact optimality, give a uniform guarantee for growing weights, or estimate physical endurance. At fixed weight the rate in bits per cell tends to zero.

Code, proofs in Lean and test data are under MIT. The paper and other prose are under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
