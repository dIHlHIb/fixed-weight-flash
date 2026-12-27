import Flash.Cycle
/-!
# Tile loops and the exchange that merges two of them

A node is a tile `t`, a label `l` and a depth `z ≥ 1`. The label `r + 1` is the column that goes up
(depth decreasing), the labels `0, …, r` form the spiral that goes down. The tiles are abstract
here: `up t j` and `dn t j` are the neighbours of `t` in direction `j < r`.
-/
namespace Flash

structure Node (β : Type) where
  t : β
  l : Nat
  z : Nat

theorem Node.ext' {β : Type} {p q : Node β} (h₁ : p.t = q.t) (h₂ : p.l = q.l) (h₃ : p.z = q.z) :
    p = q := by
  cases p; cases q; cases h₁; cases h₂; cases h₃; rfl

section
variable {β : Type} (r : Nat) (up dn : β → Nat → β)

open Classical in
/-- The successor of a node, given the set `E` of exchanges (`E t j`: the tiles `t` and `up t j`
are joined by an exchange) and the bottoms `Z`. -/
noncomputable def nxt (E : β → Nat → Prop) (Z : β → Nat) (p : Node β) : Node β :=
  if p.l = r + 1 then
    if p.z = 1 then ⟨p.t, 0, 1⟩
    else if E (dn p.t (p.z / 3)) (p.z / 3) ∧ p.z % 3 = 2 then ⟨dn p.t (p.z / 3), 1, p.z + 1⟩
    else ⟨p.t, r + 1, p.z - 1⟩
  else if p.l = r then
    if E p.t (p.z / 3) ∧ p.z % 3 = 1 then ⟨up p.t (p.z / 3), r + 1, p.z⟩
    else ⟨p.t, 0, p.z + 1⟩
  else if p.l = r - 1 ∧ p.z = Z p.t then ⟨p.t, r + 1, p.z + 1⟩
  else ⟨p.t, p.l + 1, p.z⟩

/-- The spiral nodes given up by an exchange at the lower tile. -/
def Lost (E : β → Nat → Prop) (p : Node β) : Prop :=
  (p.z % 3 = 2 ∧ E p.t (p.z / 3)) ∨ (p.l = 0 ∧ 3 ≤ p.z ∧ p.z % 3 = 0 ∧ E p.t (p.z / 3 - 1))

/-- The nodes used by the tiles in `T`. -/
def Used (E : β → Nat → Prop) (Z : β → Nat) (T : β → Prop) (p : Node β) : Prop :=
  T p.t ∧ 1 ≤ p.z ∧
    ((p.l = r + 1 ∧ p.z ≤ Z p.t + 1) ∨
      (p.l ≤ r ∧ p.z ≤ Z p.t ∧ ¬ (p.z = Z p.t ∧ p.l = r) ∧ ¬ Lost E p))

variable {r up dn} {E : β → Nat → Prop} {Z : β → Nat}

/-- The steps along one level of the spiral. -/
theorem seg_level (t : β) (z : Nat) (hz : z ≠ Z t) :
    ∀ k, k ≤ r → Seg (nxt r up dn E Z) ⟨t, r - k, z⟩ ⟨t, r, z⟩
      (fun p => p.t = t ∧ p.z = z ∧ r - k ≤ p.l ∧ p.l ≤ r) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Seg.one _ fun x => ⟨?_, ?_⟩
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3, h4⟩; exact Node.ext' h1 (by simp at *; omega) h2
  | succ k ih =>
    intro hk
    have e : nxt r up dn E Z ⟨t, r - (k + 1), z⟩ = ⟨t, r - k, z⟩ := by
      simp only [nxt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by simp [hz])]
      congr 1; omega
    refine Seg.append (S := fun p => p = ⟨t, r - (k + 1), z⟩) (Seg.one _ (fun x => Iff.rfl))
      (by rw [e]; exact ih (by omega)) ?_ ?_
    · rintro x rfl ⟨_, _, h, _⟩
      simp only at h; omega
    · intro x
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        · refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only <;> omega
        · exact ⟨h1, h2, by omega, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases h : x.l = r - (k + 1)
        · exact .inl (Node.ext' h1 h h2)
        · exact .inr ⟨h1, h2, by omega, h4⟩

/-- The last level of the spiral, without the label `r`. -/
theorem seg_last (hr : 2 ≤ r) (t : β) :
    ∀ k, k ≤ r - 1 → Seg (nxt r up dn E Z) ⟨t, r - 1 - k, Z t⟩ ⟨t, r - 1, Z t⟩
      (fun p => p.t = t ∧ p.z = Z t ∧ r - 1 - k ≤ p.l ∧ p.l ≤ r - 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Seg.one _ fun x => ⟨?_, ?_⟩
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3, h4⟩; exact Node.ext' h1 (by simp at *; omega) h2
  | succ k ih =>
    intro hk
    have e : nxt r up dn E Z ⟨t, r - 1 - (k + 1), Z t⟩ = ⟨t, r - 1 - k, Z t⟩ := by
      simp only [nxt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega
    refine Seg.append (S := fun p => p = ⟨t, r - 1 - (k + 1), Z t⟩) (Seg.one _ (fun x => Iff.rfl))
      (by rw [e]; exact ih (by omega)) ?_ ?_
    · rintro x rfl ⟨_, _, h, _⟩
      simp only at h; omega
    · intro x
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        · refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only <;> omega
        · exact ⟨h1, h2, by omega, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases h : x.l = r - 1 - (k + 1)
        · exact .inl (Node.ext' h1 h h2)
        · exact .inr ⟨h1, h2, by omega, h4⟩

/-- The whole spiral of a tile that takes part in no exchange, from depth `Z t - k`. -/
theorem seg_down (hr : 2 ≤ r) (t : β) (h0 : ∀ j, ¬ E t j) :
    ∀ k, k < Z t → Seg (nxt r up dn E Z) ⟨t, 0, Z t - k⟩ ⟨t, r - 1, Z t⟩
      (fun p => p.t = t ∧ Z t - k ≤ p.z ∧ p.z ≤ Z t ∧ p.l ≤ r ∧ ¬ (p.z = Z t ∧ p.l = r)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have := seg_last (up := up) (dn := dn) (E := E) (Z := Z) hr t (r - 1) (Nat.le_refl _)
    rw [Nat.sub_self] at this
    refine this.iff fun x => ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, by omega, by omega, by omega⟩
  | succ k ih =>
    intro hk
    have l := seg_level (up := up) (dn := dn) (E := E) (Z := Z) t (Z t - (k + 1)) (by omega) r
      (Nat.le_refl _)
    rw [Nat.sub_self] at l
    have e : nxt r up dn E Z ⟨t, r, Z t - (k + 1)⟩ = ⟨t, 0, Z t - k⟩ := by
      simp only [nxt]
      rw [if_neg (by omega), if_pos trivial, if_neg (fun h => h0 _ h.1)]
      congr 1; omega
    refine Seg.append l (by rw [e]; exact ih (by omega)) ?_ ?_
    · rintro x ⟨_, h, _⟩ ⟨_, h', _⟩; omega
    · intro x
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact ⟨h1, by omega, by omega, by omega, by omega⟩
        · exact ⟨h1, by omega, by omega, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        by_cases h : x.z = Z t - (k + 1)
        · exact .inl ⟨h1, h, by omega, h4⟩
        · exact .inr ⟨h1, by omega, h3, h4, h5⟩

/-- The column going up from depth `k + 1`. -/
theorem seg_up (t : β) (h0 : ∀ j, ¬ E (dn t j) j) :
    ∀ k, Seg (nxt r up dn E Z) ⟨t, r + 1, k + 1⟩ ⟨t, r + 1, 1⟩
      (fun p => p.t = t ∧ p.l = r + 1 ∧ 1 ≤ p.z ∧ p.z ≤ k + 1) := by
  intro k
  induction k with
  | zero =>
    refine Seg.one _ fun x => ⟨?_, ?_⟩
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3, h4⟩; exact Node.ext' h1 h2 (by simp only; omega)
  | succ k ih =>
    have e : nxt r up dn E Z ⟨t, r + 1, k + 1 + 1⟩ = ⟨t, r + 1, k + 1⟩ := by
      simp only [nxt]
      rw [if_pos trivial, if_neg (by omega), if_neg (fun h => h0 _ h.1)]
      congr 1
    refine Seg.append (S := fun p => p = ⟨t, r + 1, k + 1 + 1⟩) (Seg.one _ (fun x => Iff.rfl))
      (by rw [e]; exact ih) ?_ ?_
    · rintro x rfl ⟨_, _, _, h⟩
      simp only at h; omega
    · intro x
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        · refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only <;> omega
        · exact ⟨h1, h2, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases h : x.z = k + 1 + 1
        · exact .inl (Node.ext' h1 h2 h)
        · exact .inr ⟨h1, h2, by omega, by omega⟩

/-- One tile alone is a cycle. -/
theorem tile_cycle (hr : 2 ≤ r) (t : β) (hZ : 1 ≤ Z t) (h0 : ∀ j, ¬ E t j)
    (h1 : ∀ j, ¬ E (dn t j) j) :
    Seg (nxt r up dn E Z) (nxt r up dn E Z ⟨t, r + 1, 1⟩) ⟨t, r + 1, 1⟩
      (Used r E Z (fun s => s = t)) := by
  have d := seg_down (up := up) (dn := dn) (E := E) (Z := Z) hr t h0 (Z t - 1) (by omega)
  have u := seg_up (r := r) (up := up) (dn := dn) (E := E) (Z := Z) t h1 (Z t)
  have e1 : nxt r up dn E Z ⟨t, r + 1, 1⟩ = ⟨t, 0, Z t - (Z t - 1)⟩ := by
    simp only [nxt]
    rw [if_pos trivial, if_pos trivial]
    congr 1; omega
  have e2 : nxt r up dn E Z ⟨t, r - 1, Z t⟩ = ⟨t, r + 1, Z t + 1⟩ := by
    simp only [nxt]
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨trivial, trivial⟩]
  rw [e1]
  refine Seg.append d (by rw [e2]; exact u) ?_ ?_
  · rintro x ⟨_, _, _, h, _⟩ ⟨_, h', _⟩; omega
  · intro x
    have nl : x.t = t → ¬ Lost E x := by
      rintro h (⟨_, h'⟩ | ⟨_, _, _, h'⟩)
      · exact h0 _ (h ▸ h')
      · exact h0 _ (h ▸ h')
    constructor
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by omega, .inr ⟨h4, by rw [h1]; exact h3, by rw [h1]; exact h5, nl h1⟩⟩
      · exact ⟨h1, h3, .inl ⟨h2, by rw [h1]; exact h4⟩⟩
    · rintro ⟨h1, h2, h | h⟩
      · rw [h1] at h; exact .inr ⟨h1, h.1, h2, h.2⟩
      · rw [h1] at h; exact .inl ⟨h1, by omega, h.2.1, h.1, h.2.2.1⟩

end
end Flash
