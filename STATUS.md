# Verification notes

## The theorem

[Definitions](lean/Flash/Statement.lean) · [Main results](lean/Flash/Main.lean) · [Examples](lean/Flash/Examples.lean)

* `main` gives the bound with loss constant $10w$ and threshold $10w^2+14w$. `choose_counts` exhibits a duplicate-free enumeration of exactly the target layer. The loss inequality uses addition, avoiding truncated subtraction.
* `IsCode.step` tests both the circular cell index and the circular list index. `IsCode.seam` shows that at length at least two the final cell is used as a source and that the code length is at least $n$. This complements the quantitative guarantee, which can be empty at small lengths.
* `four_966` and `four_ten_thousand` give positive numerical guarantees using the Pascal identities. `efficiency` gives the explicit relative estimate with balance and rotation closure. `efficiency_tends_to_one` states the fractional lower bound for each desired accuracy and all sufficiently large lengths.
* `paper_constants` weakens the shorter construction's guarantee to the constants of §6. The derivation via rows, the geometric routing and the resource analysis for rank and unrank are paper arguments. No program is extracted from the formal proof.

The separate sum over ordered gaps in §10 gives a stronger bound on paper. Neither that sum nor its union bound is asserted by the final Lean statements.

## Examples

The row implementations agree on all 303,470 ranks in the three examples. Separate bit-mask checks verify every physical step. Negative controls include missing closure, duplicates and reverse moves. The example generator accepts supplied rows.

The second construction in `shorter.py` checks complete lifted cycles at $(w,n)=(4,60),(4,75),(4,90)$. At $(5,104)$ and $(4,216)$ it checks a single representative circuit, including the final move to the first word shifted one cell, and tests for distinct full-period rotation classes. At 216 it also compares the classes satisfying the gap condition against an independent composition count. The small examples below the threshold carry no general guarantee.

## Checks and limits

`sh check.sh` runs the finite checks and compiles every module with Lean 4.19.0 and its core library. The combined dependencies of the audited results are `propext`, `Classical.choice` and `Quot.sound`. The programs and the account of prior work are outside the formal proof.

AI systems wrote the text, proofs and programs. Independent AI reviews re-derived the arguments and checked finite cases. No human expert or journal has reviewed this work. Priority remains unconfirmed. The searches included preprints, citing papers, blogs and public proof repositories, with incomplete coverage of full texts and recent uploads.
