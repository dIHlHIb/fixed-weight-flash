import Flash.Join
/-!
# Tuning the length: raising the bottom of a tile by one removes `r + 2` nodes
-/
namespace Flash

variable {β : Type} {r : Nat} {E : β → Nat → Prop}

/-- Raising one bottom by one level shortens the cycle by exactly `r + 2`. -/
theorem raise_one (hr : 2 ≤ r) {T : β → Prop} (hE : ∀ t j, E t j → j < r) {Z Z' : β → Nat} {t : β}
    (ht : T t) (hz : Z t = Z' t + 1) (hz' : 3 * r + 2 ≤ Z' t) (ho : ∀ s, s ≠ t → Z' s = Z s)
    {l l' : List (Node β)} (n : l.Nodup) (m : ∀ x, x ∈ l ↔ Used r E Z T x)
    (n' : l'.Nodup) (m' : ∀ x, x ∈ l' ↔ Used r E Z' T x) : l.length = l'.length + (r + 2) := by
  let D : List (Node β) := (⟨t, r + 1, Z t + 1⟩ :: ⟨t, r, Z' t⟩ ::
    (List.range r).map fun i => ⟨t, i, Z t⟩)
  have mD : ∀ x : Node β, x ∈ D ↔ x.t = t ∧ ((x.l = r + 1 ∧ x.z = Z t + 1) ∨ (x.l = r ∧ x.z = Z' t) ∨
      (x.l < r ∧ x.z = Z t)) := by
    intro x
    simp only [D, List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨i, h, rfl⟩)
      · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨rfl, .inr (.inr ⟨h, rfl⟩)⟩
    · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact .inl (Node.ext' h h1 h2)
      · exact .inr (.inl (Node.ext' h h1 h2))
      · exact .inr (.inr ⟨x.l, h1, Node.ext' h.symm rfl h2.symm⟩)
  have nD : D.Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, nodup_map (nodup_range r) ?_⟩⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range, not_or, not_exists, not_and]
      refine ⟨fun h => ?_, fun i hi h => ?_⟩
      · have := congrArg Node.l h; simp only at this; omega
      · have := congrArg Node.l h; simp only at this; omega
    · simp only [List.mem_map, List.mem_range, not_exists, not_and]
      intro i hi h
      have := congrArg Node.l h; simp only at this; omega
    · intro x _ y _ h; exact congrArg Node.l h
  have dl : D.length = r + 2 := by simp [D]
  have nl : ∀ x : Node β, 3 * r + 1 ≤ x.z → ¬ Lost E x := by
    rintro x h (⟨h1, h2⟩ | ⟨_, _, h1, h2⟩)
    · have := hE _ _ h2; omega
    · have := hE _ _ h2; omega
  have key := nodup_length_eq (l := l) (m := l' ++ D) n ?_ ?_
  · rw [key, List.length_append, dl]
  · refine nodup_append.2 ⟨n', nD, ?_⟩
    rintro x hx y hy rfl
    obtain ⟨_, _, h⟩ := (m' x).1 hx
    obtain ⟨h1, h2⟩ := (mD x).1 hy
    rw [h1] at h
    omega
  · intro x
    rw [List.mem_append, m, m', mD]
    unfold Used
    by_cases hx : x.t = t
    · rw [hx]
      constructor
      · rintro ⟨_, h1, h2 | ⟨h2, h3, h4, h5⟩⟩
        · by_cases h : x.z = Z t + 1
          · exact .inr ⟨rfl, .inl ⟨h2.1, h⟩⟩
          · exact .inl ⟨ht, h1, .inl ⟨h2.1, by omega⟩⟩
        · by_cases h : x.z = Z t
          · exact .inr ⟨rfl, .inr (.inr ⟨by omega, h⟩)⟩
          · by_cases h' : x.z = Z' t ∧ x.l = r
            · exact .inr ⟨rfl, .inr (.inl ⟨h'.2, h'.1⟩)⟩
            · exact .inl ⟨ht, h1, .inr ⟨h2, by omega, h', h5⟩⟩
      · rintro (⟨_, h1, h2 | ⟨h2, h3, h4, h5⟩⟩ | ⟨_, h⟩)
        · exact ⟨ht, h1, .inl (by omega)⟩
        · exact ⟨ht, h1, .inr ⟨h2, by omega, by omega, h5⟩⟩
        · rcases h with h | h | h
          · exact ⟨ht, by omega, .inl (by omega)⟩
          · exact ⟨ht, by omega, .inr ⟨by omega, by omega, by omega, nl x (by omega)⟩⟩
          · exact ⟨ht, by omega, .inr ⟨by omega, by omega, by omega, nl x (by omega)⟩⟩
    · rw [ho _ hx]
      constructor
      · intro h; exact .inl h
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h hx

/-- Any number `d` of raised bottoms up to the number of tiles is possible, one level for each of
`d` tiles, and the length drops by `(r + 2) d`. -/
theorem tune (hr : 2 ≤ r) {T : List β} (nT : T.Nodup) (hE : ∀ t j, E t j → j < r) {Z : β → Nat}
    (hZ : ∀ t ∈ T, 3 * r + 3 ≤ Z t)
    (ex : ∀ Z' : β → Nat, (∀ t, Z' t ≤ Z t ∧ Z t ≤ Z' t + 1) →
      ∃ l : List (Node β), l.Nodup ∧ ∀ x, x ∈ l ↔ Used r E Z' (· ∈ T) x)
    {l : List (Node β)} (n : l.Nodup) (m : ∀ x, x ∈ l ↔ Used r E Z (· ∈ T) x) :
    ∀ d, d ≤ T.length → ∃ Z' : β → Nat, (∀ t, Z' t ≤ Z t ∧ Z t ≤ Z' t + 1) ∧
      (∀ t ∈ T.drop d, Z' t = Z t) ∧
      ∀ l' : List (Node β), l'.Nodup → (∀ x, x ∈ l' ↔ Used r E Z' (· ∈ T) x) →
        l.length = l'.length + (r + 2) * d := by
  classical
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨Z, fun t => ⟨Nat.le_refl _, Nat.le_succ _⟩, fun _ _ => rfl, fun l' n' m' => ?_⟩
    exact nodup_length_eq n n' fun x => (m x).trans (m' x).symm
  | succ d ih =>
    intro hd
    obtain ⟨Z', h1, h2, h3⟩ := ih (by omega)
    have hd' : d < T.length := by omega
    have hdrop : T.drop d = T[d] :: T.drop (d + 1) := List.drop_eq_getElem_cons hd'
    have nd : (T.drop d).Nodup := nT.sublist (List.drop_sublist _ _)
    rw [hdrop] at nd
    have hn := (List.nodup_cons.1 nd).1
    have htT : T[d] ∈ T := List.getElem_mem hd'
    have hZt : Z' T[d] = Z T[d] := h2 _ (by rw [hdrop]; exact List.mem_cons_self ..)
    have b := hZ _ htT
    refine ⟨fun s => if s = T[d] then Z s - 1 else Z' s, ?_, ?_, ?_⟩
    · intro s
      by_cases hs : s = T[d]
      · simp only [if_pos hs]; omega
      · simp only [if_neg hs]; exact h1 s
    · intro s hs
      have : s ≠ T[d] := fun e => hn (e ▸ hs)
      simp only [if_neg this]
      exact h2 s (by rw [hdrop]; exact List.mem_cons_of_mem _ hs)
    · intro l' n' m'
      obtain ⟨l₁, n₁, m₁⟩ := ex Z' h1
      have e1 := h3 l₁ n₁ m₁
      have e2 := raise_one hr hE (T := (· ∈ T)) (t := T[d]) htT
        (Z := Z') (Z' := fun s => if s = T[d] then Z s - 1 else Z' s)
        (by simp only [if_true]; omega) (by simp only [if_true]; omega)
        (fun s hs => by simp only [if_neg hs]) n₁ m₁ n' m'
      rw [e1, e2, Nat.mul_succ]; omega

end Flash
