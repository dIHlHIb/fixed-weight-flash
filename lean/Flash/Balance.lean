import Flash.Statement
import Flash.Geometry
/-!
# In every cyclic code all cells are sources equally often

Conservation of ones at each cell; no property of the construction is used.
-/
namespace Flash

theorem sum_sub (r : Nat) (b c : Vec) : sum r (fun i => b i - c i) = sum r b - sum r c := by
  induction r with
  | zero => simp [sum]
  | succ r ih => simp only [sum, ih]; omega

theorem sum_swap (r s : Nat) (g : Nat → Nat → Int) :
    sum r (fun i => sum s (fun j => g i j)) = sum s (fun j => sum r (fun i => g i j)) := by
  induction r with
  | zero => simp only [sum]; rw [sum_zero]
  | succ r ih => simp only [sum]; rw [ih, ← sum_add]

theorem sum_const (r : Nat) (c : Int) : sum r (fun _ => c) = r * c := by
  induction r with
  | zero => simp [sum]
  | succ r ih => simp only [sum, ih]; rw [Int.natCast_add, Int.add_mul]; simp

theorem sum_tele (r : Nat) (g : Vec) : sum r (fun i => g (i + 1) - g i) = g r - g 0 := by
  induction r with
  | zero => simp [sum]
  | succ r ih => simp only [sum, ih]; omega

theorem count_eq_sum (l : List Nat) (j : Nat) :
    (l.count j : Int) = sum l.length (fun i => if l[i]? = some j then 1 else 0) := by
  have : ∀ k, k ≤ l.length → ((l.take k).count j : Int) =
      sum k (fun i => if l[i]? = some j then 1 else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [sum]
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      simp only [sum]
      rw [← ih (by omega), List.take_succ, List.count_append, List.getElem?_eq_getElem hk']
      simp only [Option.toList, Option.some.injEq, List.count_cons, List.count_nil, beq_iff_eq]
      split <;> simp
  have h := this l.length (Nat.le_refl _)
  rwa [List.take_length] at h

/-- The effect of a push on one cell. -/
theorem push_cell {n s j : Nat} (hn : 2 ≤ n) {a b : Word} (ha : a.length = n) (h : Push n s a b)
    (hj : j < n) :
    ((if b[j]? = some true then 1 else 0) - (if a[j]? = some true then 1 else 0) : Int) =
      (if (s + 1) % n = j then 1 else 0) - (if s = j then 1 else 0) := by
  obtain ⟨hs, h1, h2, rfl⟩ := h
  have hne : (s + 1) % n ≠ s := by
    by_cases e : s + 1 < n
    · rw [Nat.mod_eq_of_lt e]; omega
    · rw [show s + 1 = n by omega, Nat.mod_self]; omega
  have hm : (s + 1) % n < n := Nat.mod_lt _ (by omega)
  rw [List.getElem?_set, List.getElem?_set, List.length_set, ha]
  by_cases e1 : (s + 1) % n = j
  · subst e1
    rw [h2, if_pos rfl, if_pos hm, if_neg (show ¬ s = (s + 1) % n by omega), if_pos rfl]
    simp
  · rw [if_neg e1, if_neg e1]
    by_cases e2 : s = j
    · subst e2; rw [h1]; simp [hs]
    · simp [e2]

/-- **Balance.** -/
theorem balanced {n w : Nat} (hn : 2 ≤ n) {G : List Word} {src : List Nat} (h : IsCode n w G src) :
    Balanced n G src := by
  let N := G.length
  let x : Nat → Nat := fun i => (src[i]?).getD 0
  have hx : ∀ i, i < N → src[i]? = some (x i) ∧ x i < n := by
    intro i hi
    obtain ⟨a, b, j, _, _, h3, h4⟩ := h.step i hi
    simp only [x, h3]; exact ⟨rfl, h4.1⟩
  let o : Nat → Vec := fun j i => if (G[i % N]?).bind (·[j]?) = some true then 1 else 0
  have hN : 0 < N := h.nonempty
  let cnt : Vec := fun j => sum N (fun i => if x i = j then 1 else 0)
  have hcnt : ∀ j, (src.count j : Int) = cnt j := by
    intro j
    rw [count_eq_sum, h.src_length]
    refine sum_congr fun i hi => ?_
    rw [(hx i hi).1]; simp only [Option.some.injEq]
  -- conservation
  have cons : ∀ j, j < n → sum N (fun i => if (x i + 1) % n = j then 1 else 0) = cnt j := by
    intro j hj
    have t := sum_tele N (o j)
    have e : o j N = o j 0 := by simp only [o]; rw [Nat.mod_self, Nat.zero_mod]
    rw [e, Int.sub_self, sum_congr (c := fun i => (if (x i + 1) % n = j then 1 else 0) -
      (if x i = j then 1 else 0))] at t
    · rw [sum_sub] at t; simp only [cnt]; omega
    · intro i hi
      obtain ⟨a, b, s, h1, h2, h3, h4⟩ := h.step i hi
      have hs : x i = s := by simp only [x, h3]; rfl
      have la := (h.layer a (List.mem_of_getElem? h1)).1
      have := push_cell hn la h4 hj
      simp only [o, N]
      rw [Nat.mod_eq_of_lt hi, h1, h2, hs]
      exact this
  have const : ∀ j, j < n → cnt j = cnt 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega), ← cons (j + 1) hj]
      refine sum_congr fun i hi => ?_
      have hxi := (hx i hi).2
      by_cases e : x i + 1 < n
      · rw [Nat.mod_eq_of_lt e]
        by_cases e' : x i = j
        · rw [if_pos e', if_pos (by omega)]
        · rw [if_neg e', if_neg (by omega)]
      · rw [show x i + 1 = n by omega, Nat.mod_self, if_neg (by omega), if_neg (by omega)]
  have total : sum n cnt = N := by
    simp only [cnt]
    rw [sum_swap, sum_congr (c := fun _ => 1), sum_one]
    intro i hi
    rw [sum_congr (c := fun j => if j = x i then 1 else 0), sum_single (hx i hi).2]
    intro j _
    by_cases e : x i = j
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg fun k => e k.symm]
  intro j hj
  have h1 : sum n cnt = n * cnt j := by
    rw [sum_congr (c := fun _ => cnt j) fun i hi => (const i hi).trans (const j hj).symm, sum_const]
  rw [total, ← hcnt j] at h1
  exact (Int.ofNat.inj (h1.trans (Int.natCast_mul _ _).symm)).symm

end Flash
