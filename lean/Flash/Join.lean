import Flash.Tile
/-!
# The exchange between two tiles, and growing a tree of tiles
-/
namespace Flash

variable {β : Type} {r : Nat} {up dn : β → Nat → β} {E : β → Nat → Prop} {Z : β → Nat}

/-- The set of exchanges with one more. -/
def addE (E : β → Nat → Prop) (lo : β) (j : Nat) : β → Nat → Prop :=
  fun t i => E t i ∨ (t = lo ∧ i = j)

open Classical in
/-- **Exchange.** Two disjoint sets of tiles, each forming one cycle, become one cycle by the
exchange in direction `j` between a tile `lo` of the second and `up lo j` in the first. -/
theorem join (hr : 2 ≤ r) (ud : ∀ t j, up (dn t j) j = t) (du : ∀ t j, dn (up t j) j = t)
    {T₁ T₂ T : β → Prop} {lo : β} {j : Nat} (hj : j < r)
    (h₁ : ∀ p, Used r E Z T₁ p → Seg (nxt r up dn E Z) (nxt r up dn E Z p) p (Used r E Z T₁))
    (h₂ : ∀ p, Used r E Z T₂ p → Seg (nxt r up dn E Z) (nxt r up dn E Z p) p (Used r E Z T₂))
    (disj : ∀ t, T₁ t → T₂ t → False) (hT : ∀ t, (T₁ t ∨ T₂ t) ↔ T t)
    (lo2 : T₂ lo) (hi1 : T₁ (up lo j)) (nE : ¬ E lo j)
    (Z1 : 3 * r + 2 ≤ Z (up lo j)) (Z2 : 3 * r + 2 ≤ Z lo) (p : Node β)
    (hp : Used r (addE E lo j) Z T p) :
    Seg (nxt r up dn (addE E lo j) Z) (nxt r up dn (addE E lo j) Z p) p
      (Used r (addE E lo j) Z T) := by
  have ne : up lo j ≠ lo := fun e => disj lo (e ▸ hi1) lo2
  have q0 : (3 * j + 1) / 3 = j := by omega
  have q1 : (3 * j + 2) / 3 = j := by omega
  have q2 : (3 * j + 3) / 3 - 1 = j := by omega
  have r0 : (3 * j + 1) % 3 = 1 := by omega
  have r1 : (3 * j + 2) % 3 = 2 := by omega
  have r2 : (3 * j + 3) % 3 = 0 := by omega
  -- the cut nodes
  have ua : Used r E Z T₁ ⟨up lo j, r + 1, 3 * j + 2⟩ :=
    ⟨hi1, by simp only; omega, .inl ⟨rfl, by simp only; omega⟩⟩
  have uc : Used r E Z T₂ ⟨lo, r, 3 * j + 1⟩ := by
    refine ⟨lo2, by simp only; omega, .inr ⟨Nat.le_refl _, by simp only; omega, by simp only; omega, ?_⟩⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp only at h <;> omega
  have fa : nxt r up dn E Z ⟨up lo j, r + 1, 3 * j + 2⟩ = ⟨up lo j, r + 1, 3 * j + 1⟩ := by
    simp only [nxt]
    rw [if_pos trivial, if_neg (by omega), if_neg (by rw [q1, du]; exact fun h => nE h.1)]
    congr 1
  have fc : nxt r up dn E Z ⟨lo, r, 3 * j + 1⟩ = ⟨lo, 0, 3 * j + 2⟩ := by
    simp only [nxt]
    rw [if_neg (by omega), if_pos trivial, if_neg (by rw [q0]; exact fun h => nE h.1)]
  have gc : nxt r up dn (addE E lo j) Z ⟨lo, r, 3 * j + 1⟩ = ⟨up lo j, r + 1, 3 * j + 1⟩ := by
    simp only [nxt]
    rw [if_neg (by omega), if_pos trivial, if_pos ⟨by rw [q0]; exact .inr ⟨rfl, rfl⟩, r0⟩, q0]
  have ga : nxt r up dn (addE E lo j) Z ⟨up lo j, r + 1, 3 * j + 2⟩ = ⟨lo, 1, 3 * j + 3⟩ := by
    simp only [nxt]
    rw [if_pos trivial, if_neg (by omega), if_pos ⟨by rw [q1, du]; exact .inr ⟨rfl, rfl⟩, r1⟩, q1, du]
  -- the dropped part
  have sk1 : ∀ k, k ≤ r → Skip (nxt r up dn E Z) ⟨lo, r - k, 3 * j + 2⟩
      ((List.range' (r - k) (k + 1)).map fun l => ⟨lo, l, 3 * j + 2⟩) ⟨lo, 0, 3 * j + 3⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : nxt r up dn E Z ⟨lo, r, 3 * j + 2⟩ = ⟨lo, 0, 3 * j + 3⟩ := by
        simp only [nxt]
        rw [if_neg (by omega), if_pos trivial, if_neg (by omega)]
      exact .cons (by rw [Nat.sub_zero, e]; exact .nil _)
    | succ k ih =>
      intro hk
      have e : nxt r up dn E Z ⟨lo, r - (k + 1), 3 * j + 2⟩ = ⟨lo, r - k, 3 * j + 2⟩ := by
        simp only [nxt]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        congr 1; omega
      rw [List.range'_succ, List.map_cons]
      refine .cons ?_
      rw [e, show r - (k + 1) + 1 = r - k from by omega]
      exact ih (by omega)
  have sk : Skip (nxt r up dn E Z) (nxt r up dn E Z ⟨lo, r, 3 * j + 1⟩)
      (((List.range' (r - r) (r + 1)).map fun l => (⟨lo, l, 3 * j + 2⟩ : Node β)) ++
        [⟨lo, 0, 3 * j + 3⟩]) ⟨lo, 1, 3 * j + 3⟩ := by
    have e : nxt r up dn E Z ⟨lo, 0, 3 * j + 3⟩ = ⟨lo, 1, 3 * j + 3⟩ := by
      simp only [nxt]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [fc]
    have := sk1 r (Nat.le_refl _)
    rw [Nat.sub_self] at this ⊢
    exact this.append (.cons (by rw [e]; exact .nil _))
  have mD : ∀ x : Node β, x ∈ (((List.range' (r - r) (r + 1)).map
      fun l => (⟨lo, l, 3 * j + 2⟩ : Node β)) ++ [⟨lo, 0, 3 * j + 3⟩]) ↔
      x.t = lo ∧ ((x.l ≤ r ∧ x.z = 3 * j + 2) ∨ (x.l = 0 ∧ x.z = 3 * j + 3)) := by
    intro x
    simp only [List.mem_append, List.mem_map, List.mem_range'_1, List.mem_singleton]
    constructor
    · rintro (⟨l, h, rfl⟩ | rfl)
      · exact ⟨rfl, .inl ⟨by simp only; omega, rfl⟩⟩
      · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact .inl ⟨x.l, by omega, Node.ext' h1.symm rfl h3.symm⟩
      · exact .inr (Node.ext' h1 h2 h3)
  have lostlo : ∀ x : Node β, Lost (addE E lo j) x ↔ Lost E x ∨
      (x.t = lo ∧ ((x.z = 3 * j + 2) ∨ (x.l = 0 ∧ x.z = 3 * j + 3))) := by
    intro x
    unfold Lost addE
    constructor
    · rintro (⟨h, h' | ⟨h1, h2⟩⟩ | ⟨h, h3, h4, h' | ⟨h1, h2⟩⟩)
      · exact .inl (.inl ⟨h, h'⟩)
      · exact .inr ⟨h1, .inl (by omega)⟩
      · exact .inl (.inr ⟨h, h3, h4, h'⟩)
      · exact .inr ⟨h1, .inr ⟨h, by omega⟩⟩
    · rintro ((⟨h, h'⟩ | ⟨h, h3, h4, h'⟩) | ⟨h1, h2 | ⟨h2, h3⟩⟩)
      · exact .inl ⟨h, .inl h'⟩
      · exact .inr ⟨h, h3, h4, .inl h'⟩
      · exact .inl ⟨by omega, .inr ⟨h1, by omega⟩⟩
      · exact .inr ⟨h2, by omega, by omega, .inr ⟨h1, by omega⟩⟩
  refine Seg.rotate (merge (h₁ _ ua) (h₂ _ uc) (fun x h k => disj _ h.1 k.1) sk ?_ ?_ ?_ ?_ ga
    (gc.trans fa.symm)) hp
  · rw [mD]; rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> simp only at h <;> omega
  · intro x
    rw [mD]
    unfold Used
    rw [lostlo, ← hT]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · refine ⟨.inl h1, h2, h3.imp id ?_⟩
        rintro ⟨h5, h6, h7, h8⟩
        refine ⟨h5, h6, h7, ?_⟩
        rintro (h | h)
        · exact h8 h
        · exact disj _ h1 (h.1 ▸ lo2)
      · refine ⟨.inr h1, h2, h3.imp id ?_⟩
        rintro ⟨h5, h6, h7, h8⟩
        refine ⟨h5, h6, h7, ?_⟩
        rintro (h | ⟨h, h' | h'⟩)
        · exact h8 h
        · exact h4 ⟨h, .inl ⟨h5, h'⟩⟩
        · exact h4 ⟨h, .inr h'⟩
    · rintro ⟨h1 | h1, h2, h3⟩
      · refine .inl ⟨h1, h2, h3.imp id ?_⟩
        rintro ⟨h5, h6, h7, h8⟩
        exact ⟨h5, h6, h7, fun h => h8 (.inl h)⟩
      · refine .inr ⟨⟨h1, h2, h3.imp id ?_⟩, ?_⟩
        · rintro ⟨h5, h6, h7, h8⟩
          exact ⟨h5, h6, h7, fun h => h8 (.inl h)⟩
        · rintro ⟨h, h'⟩
          rcases h3 with h3 | h3
          · omega
          · exact h3.2.2.2 (.inr ⟨h, h'.imp (fun k => k.2) id⟩)
  · rintro x hx xa
    have hxl : x.t ≠ lo := fun e => disj _ hx.1 (e ▸ lo2)
    have a1 : ∀ i, addE E lo j x.t i ↔ E x.t i :=
      fun i => ⟨fun h => h.elim id fun h => absurd h.1 hxl, .inl⟩
    unfold nxt
    by_cases hl : x.l = r + 1
    · rw [if_pos hl, if_pos hl]
      by_cases h1 : x.z = 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        have : (addE E lo j (dn x.t (x.z / 3)) (x.z / 3) ∧ x.z % 3 = 2) ↔
            (E (dn x.t (x.z / 3)) (x.z / 3) ∧ x.z % 3 = 2) := by
          refine ⟨?_, fun h => ⟨.inl h.1, h.2⟩⟩
          rintro ⟨h | ⟨h, h'⟩, h2⟩
          · exact ⟨h, h2⟩
          · refine absurd (Node.ext' ?_ hl (by simp only; omega)) xa
            simp only
            rw [← h', ← h, ud]
        exact @ite_iff _ _ _ _ _ this _ _
    · rw [if_neg hl, if_neg hl]
      simp only [a1]
  · rintro x hx xD xc
    have a1 : ∀ i, addE E lo j (dn x.t i) i ↔ E (dn x.t i) i := by
      refine fun i => ⟨fun h => h.elim id fun h => ?_, .inl⟩
      have : x.t = up lo j := by rw [← h.1, h.2, ud]
      exact absurd hx.1 (fun k => disj _ hi1 (this ▸ k))
    unfold nxt
    by_cases hl : x.l = r + 1
    · rw [if_pos hl, if_pos hl]
      simp only [a1]
    · rw [if_neg hl, if_neg hl]
      by_cases h1 : x.l = r
      · rw [if_pos h1, if_pos h1]
        have : (addE E lo j x.t (x.z / 3) ∧ x.z % 3 = 1) ↔ (E x.t (x.z / 3) ∧ x.z % 3 = 1) := by
          refine ⟨?_, fun h => ⟨.inl h.1, h.2⟩⟩
          rintro ⟨h | ⟨h, h'⟩, h2⟩
          · exact ⟨h, h2⟩
          · exact absurd (Node.ext' h h1 (by simp only; omega)) xc
        exact @ite_iff _ _ _ _ _ this _ _
      · rw [if_neg h1, if_neg h1]

/-- Trees of tiles inside a region `Reg`, grown from the tile `t₀` one tile at a time. -/
inductive Grow (r : Nat) (up : β → Nat → β) (Reg : β → Prop) (t₀ : β) :
    List β → (β → Nat → Prop) → Prop
  | base : Grow r up Reg t₀ [t₀] (fun _ _ => False)
  | low {T E v j} : Grow r up Reg t₀ T E → j < r → up v j ∈ T → v ∉ T → Reg v →
      Grow r up Reg t₀ (v :: T) (addE E v j)
  | high {T E u j} : Grow r up Reg t₀ T E → j < r → u ∈ T → up u j ∉ T → Reg (up u j) →
      Grow r up Reg t₀ (up u j :: T) (addE E u j)

theorem Grow.reg {Reg : β → Prop} {t₀ : β} (h0 : Reg t₀) {T : List β}
    (h : Grow r up Reg t₀ T E) : T.Nodup ∧ t₀ ∈ T ∧ (∀ t ∈ T, Reg t) ∧
      ∀ t j, E t j → t ∈ T ∧ up t j ∈ T ∧ j < r := by
  induction h with
  | base => simp [h0]
  | @low T E v j _ hj hu hv hr ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨List.nodup_cons.2 ⟨hv, i1⟩, by simp [i2], ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hr
      · exact i3 t ht
    · rintro t i (h | ⟨rfl, rfl⟩)
      · have := i4 t i h
        exact ⟨by simp [this.1], by simp [this.2.1], this.2.2⟩
      · exact ⟨by simp, by simp [hu], hj⟩
  | @high T E u j _ hj hu hv hr ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨List.nodup_cons.2 ⟨hv, i1⟩, by simp [i2], ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hr
      · exact i3 t ht
    · rintro t i (h | ⟨rfl, rfl⟩)
      · have := i4 t i h
        exact ⟨by simp [this.1], by simp [this.2.1], this.2.2⟩
      · exact ⟨by simp [hu], by simp, hj⟩

/-- **One cycle through a whole tree of tiles.** -/
theorem Grow.cycle {Reg : β → Prop} {t₀ : β} (h0 : Reg t₀) (hr : 2 ≤ r)
    (ud : ∀ t j, up (dn t j) j = t) (du : ∀ t j, dn (up t j) j = t)
    (hZ : ∀ t, Reg t → 3 * r + 2 ≤ Z t) {T : List β} (h : Grow r up Reg t₀ T E) :
    ∀ p, Used r E Z (· ∈ T) p →
      Seg (nxt r up dn E Z) (nxt r up dn E Z p) p (Used r E Z (· ∈ T)) := by
  have single : ∀ (E : β → Nat → Prop) (v : β), Reg v → (∀ j, ¬ E v j) → (∀ j, ¬ E (dn v j) j) →
      ∀ p, Used r E Z (fun s => s = v) p →
        Seg (nxt r up dn E Z) (nxt r up dn E Z p) p (Used r E Z (fun s => s = v)) :=
    fun E v hv h1 h2 p hp =>
      (tile_cycle hr v (by have := hZ v hv; omega) h1 h2).rotate hp
  induction h with
  | base =>
    have e : (fun t : β => t ∈ [t₀]) = fun s => s = t₀ := by
      funext t; simp
    rw [e]
    exact single _ t₀ h0 (fun _ => id) (fun _ => id)
  | @low T E v j g hj hu hv hr' ih =>
    obtain ⟨_, _, i3, i4⟩ := g.reg h0
    refine join hr ud du hj ih (single E v hr' ?_ ?_) ?_ ?_ rfl hu ?_ (hZ _ (i3 _ hu)) (hZ _ hr')
    · exact fun i h => hv (i4 _ _ h).1
    · exact fun i h => hv (ud v i ▸ (i4 _ _ h).2.1)
    · rintro t h rfl; exact hv h
    · intro t; simp only [List.mem_cons]; exact Or.comm
    · exact fun h => hv (i4 _ _ h).1
  | @high T E u j g hj hu hv hr' ih =>
    obtain ⟨_, _, i3, i4⟩ := g.reg h0
    refine join hr ud du hj (single E _ hr' ?_ ?_) ih ?_ ?_ hu rfl ?_ (hZ _ hr') (hZ _ (i3 _ hu))
    · exact fun i h => hv (i4 _ _ h).1
    · exact fun i h => hv (ud (up u j) i ▸ (i4 _ _ h).2.1)
    · rintro t rfl h; exact hv h
    · intro t; simp only [List.mem_cons]
    · exact fun h => hv (i4 _ _ h).2.1

/-- Neighbouring tiles of a region, joined through tiles of the region. -/
inductive Conn (r : Nat) (up : β → Nat → β) (Reg : β → Prop) : β → β → Prop
  | refl (t : β) : Conn r up Reg t t
  | upS {s t : β} {j : Nat} : Conn r up Reg s t → j < r → Reg (up t j) → Conn r up Reg s (up t j)
  | dnS {s t : β} {j : Nat} : Conn r up Reg s (up t j) → j < r → Reg t → Conn r up Reg s t

/-- In a finite region a tree can be grown until it contains every tile connected to the root. -/
theorem exists_grow {Reg : β → Prop} {t₀ : β} (h0 : Reg t₀) (all : List β)
    (hall : ∀ t, Reg t → t ∈ all) :
    ∃ T E, Grow r up Reg t₀ T E ∧ ∀ t, Conn r up Reg t₀ t → t ∈ T := by
  have key : ∀ m T E, Grow r up Reg t₀ T E → all.length ≤ T.length + m →
      ∃ T E, Grow r up Reg t₀ T E ∧ ∀ t j, j < r → (t ∈ T → Reg (up t j) → up t j ∈ T) ∧
        (up t j ∈ T → Reg t → t ∈ T) := by
    intro m
    induction m with
    | zero =>
      intro T E g hm
      obtain ⟨i1, _, i3, _⟩ := g.reg h0
      have full : ∀ t, Reg t → t ∈ T := by
        intro t ht
        refine Classical.byContradiction fun hn => ?_
        have := nodup_length_le (List.nodup_cons.2 ⟨hn, i1⟩) (m := all) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hall _ ht
          · exact hall _ (i3 _ hx))
        simp only [List.length_cons] at this
        omega
      exact ⟨T, E, g, fun t j _ => ⟨fun _ => full _, fun _ => full _⟩⟩
    | succ m ih =>
      intro T E g hm
      by_cases c : ∀ t j, j < r → (t ∈ T → Reg (up t j) → up t j ∈ T) ∧
        (up t j ∈ T → Reg t → t ∈ T)
      · exact ⟨T, E, g, c⟩
      · simp only [Classical.not_forall] at c
        obtain ⟨t, j, hj, c⟩ := c
        by_cases c1 : t ∈ T → Reg (up t j) → up t j ∈ T
        · have c2 := fun h => c ⟨c1, h⟩
          simp only [Classical.not_imp] at c2
          have c3 : up t j ∈ T ∧ Reg t ∧ t ∉ T := Classical.byContradiction fun k =>
            c2 (fun a b => Classical.byContradiction fun d => k ⟨a, b, d⟩)
          exact ih _ _ (.low g hj c3.1 c3.2.2 c3.2.1) (by simp only [List.length_cons]; omega)
        · have c3 : t ∈ T ∧ Reg (up t j) ∧ up t j ∉ T := Classical.byContradiction fun k =>
            c1 (fun a b => Classical.byContradiction fun d => k ⟨a, b, d⟩)
          exact ih _ _ (.high g hj c3.1 c3.2.2 c3.2.1) (by simp only [List.length_cons]; omega)
  obtain ⟨T, E, g, c⟩ := key all.length _ _ .base (by omega)
  refine ⟨T, E, g, fun t h => ?_⟩
  induction h with
  | refl => exact (g.reg h0).2.1
  | upS _ hj hR ih => exact (c _ _ hj).1 ih hR
  | dnS _ hj hR ih => exact (c _ _ hj).2 ih hR

end Flash
