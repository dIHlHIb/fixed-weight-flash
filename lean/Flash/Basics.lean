/-!
# Small list lemmas
-/
namespace Flash

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : α) :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg fun k => hp (h.2 k)]

theorem nodup_append {α : Type} {l m : List α} :
    (l ++ m).Nodup ↔ l.Nodup ∧ m.Nodup ∧ ∀ a ∈ l, ∀ b ∈ m, a ≠ b := List.pairwise_append

/-- A duplicate-free list contained in another list is not longer. -/
theorem nodup_length_le {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro m _ _; simp
  | cons a l ih =>
    intro m nd h
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem (h a (by simp))
    have nd' := List.nodup_cons.1 nd
    have := ih (m := m₁ ++ m₂) nd'.2 (by
      intro x hx
      have h1 := h x (List.mem_cons_of_mem _ hx)
      have h2 : x ≠ a := fun e => nd'.1 (e ▸ hx)
      simp only [List.mem_append, List.mem_cons] at h1 ⊢
      rcases h1 with h1 | h1 | h1
      · exact .inl h1
      · exact absurd h1 h2
      · exact .inr h1)
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- Two duplicate-free lists with the same members have the same length. -/
theorem nodup_length_eq {α : Type} {l m : List α} (h : l.Nodup) (k : m.Nodup)
    (e : ∀ x, x ∈ l ↔ x ∈ m) : l.length = m.length :=
  Nat.le_antisymm (nodup_length_le h fun x hx => (e x).1 hx)
    (nodup_length_le k fun x hx => (e x).2 hx)

theorem nodup_range (n : Nat) : (List.range n).Nodup := List.nodup_range

theorem nodup_map {α β : Type} {f : α → β} {l : List α} (h : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := List.nodup_cons.1 h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h'.2 fun x hx y hy => inj x (by simp [hx]) y (by simp [hy])⟩
    intro hm
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    have := inj x (by simp [hx]) a (by simp) e
    exact h'.1 (this ▸ hx)

theorem nodup_flatMap {α β : Type} {f : α → List β} {l : List α} (h : l.Nodup)
    (nd : ∀ x ∈ l, (f x).Nodup)
    (dis : ∀ x ∈ l, ∀ y ∈ l, ∀ z, z ∈ f x → z ∈ f y → x = y) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := List.nodup_cons.1 h
    rw [List.flatMap_cons, nodup_append]
    refine ⟨nd a (by simp), ih h'.2 (fun x hx => nd x (by simp [hx]))
      (fun x hx y hy => dis x (by simp [hx]) y (by simp [hy])), ?_⟩
    rintro z hz z' hz' rfl
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz'
    exact h'.1 (dis a (by simp) x (by simp [hx]) z hz hzx ▸ hx)

theorem length_flatMap_const {α β : Type} {f : α → List β} {l : List α} {k : Nat}
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      ih (fun x hx => h x (by simp [hx])), List.length_cons, Nat.succ_mul]
    omega

end Flash
