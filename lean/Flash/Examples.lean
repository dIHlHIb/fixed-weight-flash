import Flash.Main
/-!
# Small checks of the definitions
-/
namespace Flash

instance (n j : Nat) (a b : Word) : Decidable (Push n j a b) := by unfold Push; infer_instance

/-- A push inside the word: `1 0 0` becomes `0 1 0`. -/
example : Push 3 0 [true, false, false] [false, true, false] := by decide
/-- A push across the seam: the last cell goes to the first. -/
example : Push 3 2 [false, false, true] [true, false, false] := by decide
/-- The reverse move is not a push. -/
example : ∀ j, j < 3 → ¬ Push 3 j [false, true, false] [true, false, false] := by decide
/-- A one cannot move onto a one. -/
example : ∀ b ∈ words 3 2, ¬ Push 3 0 [true, true, false] b := by decide
/-- Skipping a cell is not a push. -/
example : ∀ j, j < 4 → ¬ Push 4 j [true, false, false, false] [false, false, true, false] := by decide

example : choose 5 2 = 10 ∧ choose 6 3 = 20 ∧ choose 3 5 = 0 := by decide
example : (words 5 2).length = 10 := by decide

/-- A cyclic code: the three words of length 3 and weight 1. -/
theorem code_three : IsCode 3 1 [[true, false, false], [false, true, false], [false, false, true]]
    [0, 1, 2] where
  nonempty := by decide
  distinct := by decide
  layer := by unfold IsWord; decide
  src_length := rfl
  step := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl | rfl
    · exact ⟨_, _, _, rfl, rfl, rfl, by decide⟩
    · exact ⟨_, _, _, rfl, rfl, rfl, by decide⟩
    · exact ⟨_, _, _, rfl, rfl, rfl, by decide⟩

/-- Without the closing step the list is not a cyclic code. -/
theorem not_code_two : ¬ ∃ src, IsCode 3 1 [[true, false, false], [false, true, false]] src := by
  rintro ⟨src, h⟩
  obtain ⟨a, b, j, h1, h2, _, h4⟩ := h.step 1 (by decide)
  simp at h1 h2
  subst h1 h2
  have : ∀ j, j < 3 → ¬ Push 3 j [false, true, false] [true, false, false] := by decide
  exact this j h4.1 h4

/-- The hypotheses of the main theorem are satisfied, for instance at weight 4 and length 216. -/
example : LargeCode 216 4 40 := main 4 216 (by decide) (by decide)

theorem four_arith {n c0 c1 c2 c3 c4 g : Nat} (hn : n = 10000) (h0 : c0 = 1)
    (s1 : (0 + 1) * c1 + 0 * c0 = n * c0) (s2 : (1 + 1) * c2 + 1 * c1 = n * c1)
    (s3 : (2 + 1) * c3 + 2 * c2 = n * c2) (s4 : (3 + 1) * c4 + 3 * c3 = n * c3)
    (h : c4 ≤ g + 10 * 4 * n ^ 3) : 90 * c4 < 100 * g := by
  subst hn
  omega

/-- At weight 4 and length 10000 the code contains more than 90 percent of all words. -/
theorem four_ten_thousand (n : Nat) (hn : n = 10000) : ∃ (G : List Word) (src : List Nat),
    IsCode n 4 G src ∧ 90 * choose n 4 < 100 * G.length := by
  have h1 : 10 * 4 ^ 2 + 14 * 4 ≤ 10000 := by decide
  obtain ⟨G, src, h, _, _, _, h5⟩ := main 4 n (Nat.le_refl _) (Nat.le_trans h1 (Nat.le_of_eq hn.symm))
  exact ⟨G, src, h, four_arith hn (choose_zero n) (choose_step n 0) (choose_step n 1)
    (choose_step n 2) (choose_step n 3) h5⟩

end Flash

namespace Flash

/-- Even when the numerical loss bound exceeds the layer size, every cyclic code
at length at least two uses the last cell as a source and has at least n words. -/
theorem IsCode.seam {n w : Nat} {G : List Word} {src : List Nat}
    (h : IsCode n w G src) (hn : 2 ≤ n) :
    0 < src.count (n - 1) ∧ n ≤ G.length := by
  have he := balanced hn h (n - 1) (by omega)
  have hp : 0 < src.count (n - 1) := by
    have := h.nonempty
    refine Classical.byContradiction fun h0 => ?_
    rw [show src.count (n - 1) = 0 by omega, Nat.mul_zero] at he
    omega
  exact ⟨hp, Nat.le_trans (Nat.le_mul_of_pos_right n hp) (Nat.le_of_eq he)⟩

/-- A numerical lower bound from the loss estimate at a non-coprime length.
Use consecutive binomial identities to avoid expanding the Pascal recursion. -/
theorem four_966 (n : Nat) (hn : n = 966) :
    ∃ G src, IsCode n 4 G src ∧ Balanced n G src ∧ RotationClosed G ∧
      choose n 4 = 36057575295 ∧ 427455 ≤ G.length := by
  have ht : 10 * 4 ^ 2 + 14 * 4 ≤ 966 := by decide
  obtain ⟨G, src, h, b, r, _, c⟩ := main 4 n (by decide) (Nat.le_trans ht (Nat.le_of_eq hn.symm))
  refine ⟨G, src, h, b, r, ?_⟩
  have calc_bound : ∀ m a₀ a₁ a₂ a₃ a₄ g : Nat, m = 966 → a₀ = 1 →
      1 * a₁ + 0 * a₀ = m * a₀ → 2 * a₂ + 1 * a₁ = m * a₁ →
      3 * a₃ + 2 * a₂ = m * a₂ → 4 * a₄ + 3 * a₃ = m * a₃ →
      a₄ ≤ g + 40 * m ^ 3 → a₄ = 36057575295 ∧ 427455 ≤ g := by
    intro m a₀ a₁ a₂ a₃ a₄ g hm
    subst m
    omega
  exact calc_bound n _ _ _ _ _ _ hn (choose_zero n) (choose_step n 0) (choose_step n 1)
    (choose_step n 2) (choose_step n 3) c

end Flash
