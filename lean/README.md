# Lean proof

Lean 4.19.0, no other library. `sh build.sh` checks all files, prints the final statements and their axioms (expected: `propext`, `Classical.choice`, `Quot.sound`).

To read the result: `Flash/Statement.lean` (all definitions), then `Flash/Main.lean` (`main`, `theorem1`, `paper_constants`, `efficiency`, `efficiency_tends_to_one`). The constants of Section 6 of the paper are in `Flash/Binomial.lean`. The construction is in Section 10. Its additional count by ordered gaps is paper-only.

| File | Content |
|---|---|
| `Statement` | words, pushes, cyclic codes, balance, rotation closure, binomials, `LargeCode` |
| `Basics`, `Cycle` | list lemmas; paths and cycles of a successor function, merging two cycles |
| `Tile`, `Join` | the loop of one tile; the exchange; one cycle through a tree of tiles; growing the tree |
| `Adjust` | raising bottoms, the length drops by w each time |
| `Geometry` | tiles as sets of token positions, partition of each level, each step moves one token by one |
| `Connect`, `Many` | connectivity of the region of tiles; at least n tiles |
| `Words` | words from positions, a moved token is a push, the word determines anchor and positions, rotation |
| `Balance` | in every cyclic code all cells are sources equally often |
| `Lift`, `Orbit` | n rounds of a cycle whose anchor advances by 1 modulo n form a cyclic code |
| `Layer` | `choose n w` counts the words; list of the words that may be missed |
| `Binomial` | n^w ≤ 2^w w! N(n,w); the constants of Section 6 |
| `Main` | assembly and final theorems |
| `Examples`, `Audit` | positive and negative controls, a forced seam crossing, bounds at 966 and 10,000, and dependencies |

The theorems state existence. The construction is not extracted as a program; `../shorter.py` is an independent Python version of it for small lengths.
