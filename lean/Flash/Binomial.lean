import Flash.Statement
/-!
# Bounds for binomial coefficients, and the constants of the paper
-/
namespace Flash

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_step : ∀ n k, (k + 1) * choose n (k + 1) + k * choose n k = n * choose n k := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [choose]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have := ih 0
      simp only [choose, choose_zero] at *; omega
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      simp only [choose, Nat.mul_add, Nat.add_mul, Nat.one_mul] at *; omega

theorem fact_pos : ∀ w, 0 < fact w
  | 0 => by simp [fact]
  | w + 1 => Nat.mul_pos (by omega) (fact_pos w)

/-- `n^w ≤ 2^w w! N(n,w)` for `n ≥ 2 w`. -/
theorem pow_le_choose {n : Nat} : ∀ w, 2 * w ≤ n → n ^ w ≤ 2 ^ w * fact w * choose n w := by
  intro w
  induction w with
  | zero => intro _; simp [fact, choose_zero]
  | succ w ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := choose_step n w
    have h3 : n * choose n w ≤ 2 * ((w + 1) * choose n (w + 1)) := by
      have h4 : 2 * w * choose n w ≤ n * choose n w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at h4; omega
    calc n ^ (w + 1) = n ^ w * n := Nat.pow_succ ..
      _ ≤ 2 ^ w * fact w * choose n w * n := Nat.mul_le_mul_right _ h1
      _ = 2 ^ w * fact w * (n * choose n w) := by rw [Nat.mul_assoc, Nat.mul_comm (choose n w)]
      _ ≤ 2 ^ w * fact w * (2 * ((w + 1) * choose n (w + 1))) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ (w + 1) * fact (w + 1) * choose n (w + 1) := by
        rw [Nat.pow_succ, fact]; simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-! The constants of Section 6 of the paper, with `r = w - 2`. -/

def paperWidth (w : Nat) : Nat := 64 * w * 16 ^ (w - 3)
def paperB (w : Nat) : Nat := paperWidth w + 32 * w + 16
def paperJ (w : Nat) : Nat := 3 * (2 * paperB w + 1) ^ (w - 2) + 4
def paperMargin (w : Nat) : Nat := 4 * (paperB w + paperJ w + paperWidth w + w + 10)
def paperM (w : Nat) : Nat := paperMargin w + 4 * w + 5
/-- The loss constant `C` of Section 6 of the paper. -/
def paperC (w : Nat) : Nat := w * (paperM w + 1)
/-- The length threshold `n₀` of Section 6 of the paper. -/
def paperN0 (w : Nat) : Nat := 2 ^ (w + 1) * fact w * paperC w

theorem paperC_ge (w : Nat) : w * (128 * w + 100) ≤ paperC w := by
  refine Nat.mul_le_mul_left _ ?_
  unfold paperM paperMargin paperB; omega

theorem paperN0_ge (w : Nat) : w * (128 * w + 100) ≤ paperN0 w := by
  refine Nat.le_trans (paperC_ge w) ?_
  unfold paperN0
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos _) (fact_pos w))

end Flash
