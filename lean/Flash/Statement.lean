/-!
# Cyclic Gray codes of fixed weight for local rank modulation: definitions

Everything needed to read the final theorems in `Flash/Main.lean` is in this file.
Only core Lean is used.
-/
namespace Flash

/-- A binary word: the list of its cells, `true` is a one. -/
abbrev Word := List Bool

/-- `a` is a binary word of length `n` and weight `w`. -/
def IsWord (n w : Nat) (a : Word) : Prop := a.length = n ∧ a.count true = w

/-- `b` arises from `a` by the push out of cell `j`: the cells are circular (`j + 1` is taken
modulo `n`), cell `j` holds 1 and cell `j + 1` holds 0, and this `10` becomes `01`. -/
def Push (n j : Nat) (a b : Word) : Prop :=
  j < n ∧ a[j]? = some true ∧ a[(j + 1) % n]? = some false ∧
    b = (a.set j false).set ((j + 1) % n) true

/-- `G` is a cyclic code in the layer of length `n` and weight `w`: a nonempty list of distinct
words, each obtained from the one before by a push, and the first from the last. `src` lists the
cells out of which the pushes go. -/
structure IsCode (n w : Nat) (G : List Word) (src : List Nat) : Prop where
  nonempty : 0 < G.length
  distinct : G.Nodup
  layer : ∀ a ∈ G, IsWord n w a
  src_length : src.length = G.length
  step : ∀ i, i < G.length → ∃ a b j, G[i]? = some a ∧ G[(i + 1) % G.length]? = some b ∧
    src[i]? = some j ∧ Push n j a b

/-- Every cell is the source of the same number `G.length / n` of pushes. -/
def Balanced (n : Nat) (G : List Word) (src : List Nat) : Prop :=
  ∀ j, j < n → n * src.count j = G.length

/-- With a word the code contains all its rotations. -/
def RotationClosed (G : List Word) : Prop := ∀ a ∈ G, ∀ t : Nat, a.rotateLeft t ∈ G

/-- Binomial coefficients by Pascal's rule. `Flash.choose_counts` in `Flash/Layer.lean` proves that
`choose n w` is the number of words of length `n` and weight `w`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- What Theorem 1 of the paper claims at one length `n` with loss constant `C`: a cyclic code
`G` with `N(n,w) - C n^(w-1) ≤ |G| ≤ N(n,w)`, equally many pushes out of every cell, and whole
rotation classes. (The lower bound is written without subtraction.) -/
def LargeCode (n w C : Nat) : Prop :=
  ∃ (G : List Word) (src : List Nat), IsCode n w G src ∧ Balanced n G src ∧ RotationClosed G ∧
    G.length ≤ choose n w ∧ choose n w ≤ G.length + C * n ^ (w - 1)

end Flash
