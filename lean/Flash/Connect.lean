import Flash.Geometry
/-!
# The region of tiles is connected, finite and large
-/
namespace Flash

/-- The tiles in use: all gaps at least `m`. -/
def Reg (r n : Nat) (m : Int) (b : Vec) : Prop := IsTile r b ∧ Gap r n b m

section conn
variable {β : Type} {r : Nat} {up : β → Nat → β} {R : β → Prop}

theorem Conn.trans {a b c : β} (h : Conn r up R a b) (k : Conn r up R b c) : Conn r up R a c := by
  induction k with
  | refl => exact h
  | upS _ hj hR ih => exact .upS ih hj hR
  | dnS _ hj hR ih => exact .dnS ih hj hR

theorem Conn.reg {a b : β} (ha : R a) (h : Conn r up R a b) : R b := by
  cases h with
  | refl => exact ha
  | upS _ _ hR => exact hR
  | dnS _ _ hR => exact hR

theorem Conn.symm {a b : β} (ha : R a) (h : Conn r up R a b) : Conn r up R b a := by
  induction h with
  | refl => exact .refl _
  | upS k hj hR ih => exact (Conn.dnS (.refl _) hj (k.reg ha)).trans ih
  | dnS k hj hR ih => exact (Conn.upS (.refl _) hj (k.reg ha)).trans ih

end conn

theorem exists_least {P : Nat → Prop} : ∀ r, (∃ i, i < r ∧ P i) →
    ∃ i, i < r ∧ P i ∧ ∀ k, k < i → ¬ P k := by
  intro r
  induction r with
  | zero => rintro ⟨i, h, _⟩; omega
  | succ r ih =>
    rintro ⟨i, h, hp⟩
    by_cases c : ∃ i, i < r ∧ P i
    · obtain ⟨i, h1, h2⟩ := ih c
      exact ⟨i, by omega, h2⟩
    · have : i = r := Classical.byContradiction fun e => c ⟨i, by omega, hp⟩
      exact ⟨i, h, hp, fun k hk pk => c ⟨k, by omega, pk⟩⟩

theorem exists_greatest {P : Nat → Prop} : ∀ r, (∃ i, i < r ∧ P i) →
    ∃ i, i < r ∧ P i ∧ ∀ k, i < k → k < r → ¬ P k := by
  intro r
  induction r with
  | zero => rintro ⟨i, h, _⟩; omega
  | succ r ih =>
    rintro ⟨i, h, hp⟩
    by_cases c : P r
    · exact ⟨r, by omega, c, fun k h1 h2 => by omega⟩
    · have : i ≠ r := fun e => c (e ▸ hp)
      obtain ⟨i, h1, h2, h3⟩ := ih ⟨i, by omega, hp⟩
      refine ⟨i, by omega, h2, fun k h4 h5 => ?_⟩
      by_cases e : k = r
      · exact e ▸ c
      · exact h3 k h4 (by omega)

theorem sum_le {r : Nat} {b c : Vec} (h : ∀ i, i < r → b i ≤ c i) : sum r b ≤ sum r c := by
  induction r with
  | zero => exact Int.le_refl _
  | succ r ih =>
    have := ih fun i hi => h i (by omega)
    have := h r (by omega)
    simp only [sum]; omega

theorem eq_of_sum_le {r : Nat} {b c : Vec} (h : ∀ i, i < r → b i ≤ c i) (hs : sum r c ≤ sum r b) :
    ∀ i, i < r → b i = c i := by
  induction r with
  | zero => intro i hi; omega
  | succ r ih =>
    have h1 := sum_le (r := r) (b := b) (c := c) fun i hi => h i (by omega)
    have h2 := h r (by omega)
    simp only [sum] at hs
    intro i hi
    by_cases e : i = r
    · subst e; omega
    · exact ih (fun i hi => h i (by omega)) (by omega) i (by omega)

/-- Distance of two entries. -/
def dist (b c : Vec) : Vec := fun i => if b i < c i then c i - b i else b i - c i

theorem gap_up {r n j : Nat} {b : Vec} {m : Int} (hr : 2 ≤ r) (h : Gap r n b m) :
    Gap r n (up r b j) (m - 3) := by
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · simp only [up, eps]; rw [if_pos (by omega)]; split <;> split <;> omega
  · have := g1 i hi
    simp only [up, eps]; rw [if_pos (by omega), if_pos hi, if_neg (show ¬ i + 1 = 0 by omega)]
    split <;> split <;> split <;> omega
  · simp only [up, eps]; rw [if_pos (by omega), if_neg (show ¬ r - 1 = 0 by omega)]
    split <;> omega

theorem gap_dn {r n j : Nat} {b : Vec} {m : Int} (hr : 2 ≤ r) (h : Gap r n b m) :
    Gap r n (dn r b j) (m - 3) := by
  obtain ⟨g0, g1, g2⟩ := h
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · simp only [dn, eps]; rw [if_pos (by omega)]; split <;> split <;> omega
  · have := g1 i hi
    simp only [dn, eps]; rw [if_pos (by omega), if_pos hi, if_neg (show ¬ i + 1 = 0 by omega)]
    split <;> split <;> split <;> omega
  · simp only [dn, eps]; rw [if_pos (by omega), if_neg (show ¬ r - 1 = 0 by omega)]
    split <;> omega

/-- Two tiles with the same sum are connected, at the cost of 3 in the margin. -/
theorem conn_same_sum {r n : Nat} (hr : 2 ≤ r) {m : Int} {c : Vec} (hc : Reg r n m c) :
    ∀ N : Nat, ∀ b, Reg r n m b → sum r b = sum r c → sum r (dist b c) ≤ N →
      Conn r (up r) (Reg r n (m - 3)) b c := by
  intro N
  induction N with
  | zero =>
    intro b hb _ hN
    have z := eq_of_sum_le (r := r) (b := fun _ => 0) (c := dist b c)
      (fun i _ => by simp only [dist]; split <;> omega) (by rw [sum_zero]; exact hN)
    have : b = c := by
      funext i
      by_cases hi : i < r
      · have := z i hi
        simp only [dist] at this
        split at this <;> omega
      · rw [hb.1.1 i (by omega), hc.1.1 i (by omega)]
    rw [this]; exact .refl _
  | succ N ih =>
    intro b hb hs hN
    by_cases e : ∃ i, i < r ∧ c i < b i
    · by_cases e' : ∃ i, i < r ∧ b i < c i
      · obtain ⟨i, hi, hi1, hi2⟩ := exists_least r e
        obtain ⟨j, hj, hj1, hj2⟩ := exists_greatest r e'
        have hij : i ≠ j := by rintro rfl; omega
        have val : ∀ k, dn r (up r b j) i k = b k + (if k < r ∧ k = j then 1 else 0) -
            if k < r ∧ k = i then 1 else 0 := by
          intro k
          simp only [dn, up, eps]
          by_cases hk : k < r
          · simp only [hk, if_true, true_and]; omega
          · simp only [hk, if_false, false_and]
        obtain ⟨⟨t0, t1⟩, g0, g1, g2⟩ := hb
        obtain ⟨_, c0, c1, c2⟩ := hc
        have hR : Reg r n m (dn r (up r b j) i) := by
          refine ⟨isTile_dn hi (isTile_up hj ⟨t0, t1⟩), ?_, fun k hk => ?_, ?_⟩
          · rw [val]
            by_cases h0 : i = 0
            · subst h0; split <;> split <;> omega
            · split <;> split <;> omega
          · rw [val, val]
            have a1 := g1 k hk
            have a2 := c1 k hk
            by_cases h1 : k + 1 = i
            · have := hi2 k (by omega)
              subst h1
              rw [if_neg (show ¬ (k + 1 < r ∧ k + 1 = j) by omega), if_pos (show k + 1 < r ∧ k + 1 = k + 1 from ⟨hk, rfl⟩),
                if_neg (show ¬ (k < r ∧ k = k + 1) by omega)]
              by_cases h2 : k = j
              · subst h2; rw [if_pos ⟨hj, rfl⟩]; omega
              · rw [if_neg (by omega)]; omega
            · rw [if_neg (show ¬ (k + 1 < r ∧ k + 1 = i) by omega)]
              by_cases h2 : k = j
              · subst h2
                have := hj2 (k + 1) (by omega) hk
                rw [if_neg (show ¬ (k + 1 < r ∧ k + 1 = k) by omega), if_pos ⟨hj, rfl⟩,
                  if_neg (show ¬ (k < r ∧ k = i) by omega)]
                omega
              · rw [if_neg (show ¬ (k < r ∧ k = j) by omega)]
                split <;> split <;> omega
          · rw [val]
            by_cases h1 : r - 1 = j
            · subst h1; split <;> split <;> omega
            · split <;> split <;> omega
        have hU : Reg r n (m - 3) (up r b j) := ⟨isTile_up hj ⟨t0, t1⟩, gap_up hr ⟨g0, g1, g2⟩⟩
        have step : Conn r (up r) (Reg r n (m - 3)) b (dn r (up r b j) i) := by
          have h1 : Conn r (up r) (Reg r n (m - 3)) b (up r b j) := .upS (.refl _) hj hU
          have h2 : up r (dn r (up r b j) i) i = up r b j := up_dn r _ i
          rw [← h2] at h1
          exact .dnS h1 hi ⟨hR.1, hR.2.mono (by omega)⟩
        refine step.trans (ih _ hR ?_ ?_)
        · have h1 : sum r (up r b j) = sum r b + (r + 2) := by
            unfold up; rw [sum_add, sum_eps hj]
          have h2 : sum r (up r b j) = sum r (dn r (up r b j) i) + (r + 2) := by
            conv => lhs; rw [← up_dn r (up r b j) i]
            conv => lhs; unfold up
            rw [sum_add, sum_eps hi]; rfl
          omega
        · have : sum r (dist b c) = sum r (dist (dn r (up r b j) i) c) + 1 + 1 := by
            conv => rhs; rw [← sum_single hi]
            rw [← sum_add]
            have e2 : ∀ x : Int, x + sum r (fun k => if k = i then 1 else 0) =
              x + sum r (fun k => if k = j then 1 else 0) := by
              intro x; rw [sum_single hi, sum_single hj]
            rw [e2, ← sum_add]
            refine sum_congr fun k hk => ?_
            simp only [dist, val, hk, true_and]
            by_cases h1 : k = i
            · subst h1
              rw [if_neg hij, if_pos rfl]; split <;> split <;> omega
            · by_cases h2 : k = j
              · subst h2
                rw [if_neg h1, if_pos rfl]; split <;> split <;> omega
              · rw [if_neg h1, if_neg h2]; split <;> split <;> omega
          omega
      · have := eq_of_sum_le (r := r) (b := c) (c := b) (fun i hi =>
          Classical.byContradiction fun h => e' ⟨i, hi, by omega⟩) (by omega)
        obtain ⟨i, hi, h⟩ := e
        have := this i hi; omega
    · have h1 := eq_of_sum_le (r := r) (b := b) (c := c) (fun i hi =>
        Classical.byContradiction fun h => e ⟨i, hi, by omega⟩) (by omega)
      refine ih b hb hs ?_
      rw [sum_congr (c := fun _ => 0) (fun i hi => by have := h1 i hi; simp only [dist]; split <;> omega),
        sum_zero]
      omega

/-- The least vector with gaps `m`. -/
def low (m : Int) : Vec := fun i => (i + 1) * m

theorem low_le {r n : Nat} {b : Vec} {m : Int} (h : Gap r n b m) : ∀ i, i < r → low m i ≤ b i := by
  intro i
  induction i with
  | zero => intro _; simp only [low]; have := h.1; simpa using this
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h.2.1 i hi
    simp only [low] at *
    have : ((i + 1 : Nat) : Int) + 1 = ((i : Int) + 1) + 1 := by omega
    rw [this, Int.add_mul ((i : Int) + 1), Int.one_mul]; omega

/-- The sum can be lowered one at a time inside the region. -/
theorem lower {r n : Nat} {m : Int} : ∀ d : Nat, ∀ b : Vec, (∀ i, r ≤ i → b i = 0) →
    Gap r n b m → sum r (low m) + d ≤ sum r b →
    ∃ c : Vec, (∀ i, r ≤ i → c i = 0) ∧ Gap r n c m ∧ sum r c + d = sum r b := by
  intro d
  induction d with
  | zero => intro b h0 h _; exact ⟨b, h0, h, by simp⟩
  | succ d ih =>
    intro b h0 h hs
    have e : ∃ i, i < r ∧ low m i < b i := Classical.byContradiction fun hn => by
      have := sum_le (r := r) (b := b) (c := low m) fun i hi =>
        Classical.byContradiction fun h => hn ⟨i, hi, by omega⟩
      omega
    obtain ⟨i, hi, hi1, hi2⟩ := exists_least r e
    let c : Vec := fun k => b k - if k = i then 1 else 0
    have hc : sum r b = sum r c + 1 := by
      rw [← sum_single hi, ← sum_add]
      exact sum_congr fun k _ => by simp only [c]; omega
    obtain ⟨c', h1, h2, h3⟩ := ih c (fun k hk => by simp only [c]; rw [if_neg (by omega), h0 k hk]; rfl) (by
      refine ⟨?_, fun k hk => ?_, ?_⟩
      · simp only [c]
        have := h.1
        split
        · next h' => subst h'; simp only [low] at hi1; simp at hi1; omega
        · omega
      · simp only [c]
        have a := h.2.1 k hk
        by_cases h1 : k + 1 = i
        · have b1 := hi2 k (by omega)
          subst h1
          rw [if_pos rfl, if_neg (by omega)]
          simp only [low] at hi1 b1
          have : ((k + 1 : Nat) : Int) + 1 = ((k : Int) + 1) + 1 := by omega
          rw [this, Int.add_mul ((k : Int) + 1), Int.one_mul] at hi1; omega
        · rw [if_neg h1]; split <;> omega
      · simp only [c]; have := h.2.2; split <;> omega) (by omega)
    exact ⟨c', h1, h2, by omega⟩

/-- **Connectivity.** All tiles with margin `m + 6` are connected through tiles with margin `m`. -/
theorem conn_all {r n : Nat} (hr : 2 ≤ r) {m : Int} (hm : 0 ≤ m) {b₀ : Vec} (h₀ : Reg r n (m + 6) b₀) :
    ∃ t₀, Reg r n (m + 6) t₀ ∧ ∀ b, Reg r n (m + 6) b → Conn r (up r) (Reg r n m) t₀ b := by
  have nonneg : ∀ b, Reg r n (m + 6) b → 0 ≤ sum r b := by
    intro b hb
    rw [← sum_zero r]
    refine sum_le fun i hi => Int.le_trans ?_ (low_le hb.2 i hi)
    exact Int.mul_nonneg (by omega) (by omega)
  -- a tile of least sum
  have ex : ∀ N : Nat, (∃ b, Reg r n (m + 6) b ∧ sum r b ≤ N) →
      ∃ t, Reg r n (m + 6) t ∧ ∀ b, Reg r n (m + 6) b → sum r t ≤ sum r b := by
    intro N
    induction N with
    | zero =>
      rintro ⟨b, hb, h⟩
      exact ⟨b, hb, fun c hc => by have := nonneg c hc; omega⟩
    | succ N ih =>
      rintro ⟨b, hb, h⟩
      by_cases c : ∃ b, Reg r n (m + 6) b ∧ sum r b ≤ N
      · exact ih c
      · exact ⟨b, hb, fun d hd => Classical.byContradiction fun k => c ⟨d, hd, by omega⟩⟩
  obtain ⟨t, ht, hmin⟩ := ex (sum r b₀).toNat ⟨b₀, h₀, by have := nonneg _ h₀; omega⟩
  refine ⟨t, ht, ?_⟩
  have weak : ∀ {k : Int} {b : Vec}, m ≤ k → Reg r n k b → Reg r n m b :=
    fun hk h => ⟨h.1, h.2.mono hk⟩
  have weakC : ∀ {b c : Vec}, Conn r (up r) (Reg r n (m + 6 - 3)) b c → Conn r (up r) (Reg r n m) b c := by
    intro b c h
    induction h with
    | refl => exact .refl _
    | upS _ hj hR ih => exact .upS ih hj (weak (by omega) hR)
    | dnS _ hj hR ih => exact .dnS ih hj (weak (by omega) hR)
  have toN : ∀ x : Int, x ≤ (x.toNat : Int) := fun x => Int.self_le_toNat x
  have key : ∀ N : Nat, ∀ b, Reg r n (m + 6) b → sum r b ≤ N → Conn r (up r) (Reg r n m) t b := by
    intro N
    induction N with
    | zero =>
      intro b hb hN
      have e : sum r t = sum r b := by have := hmin b hb; have := nonneg t ht; omega
      exact weakC (conn_same_sum hr hb _ t ht e (toN _))
    | succ N ih =>
      intro b hb hN
      by_cases e : sum r t = sum r b
      · exact weakC (conn_same_sum hr hb _ t ht e (toN _))
      · have h1 := hmin b hb
        have d1 := Int.emod_add_ediv (sum r t) (r + 2)
        have d2 := Int.emod_add_ediv (sum r b) (r + 2)
        rw [ht.1.2] at d1
        rw [hb.1.2] at d2
        have h2 : sum r t + (r + 2) ≤ sum r b := by
          generalize sum r t / ((r : Int) + 2) = x at *
          generalize sum r b / ((r : Int) + 2) = y at *
          have : x < y := Int.lt_of_mul_lt_mul_left (a := (r : Int) + 2) (by omega) (by omega)
          have := Int.mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega)
            (show (0 : Int) ≤ (r : Int) + 2 by omega)
          rw [Int.mul_add] at this; omega
        obtain ⟨c, c1, c2, c3⟩ := lower (n := n) (m := m + 6) (r + 2) b hb.1.1 hb.2 (by
          have := sum_le (low_le ht.2); omega)
        have hc : Reg r n (m + 6) c := by
          refine ⟨⟨c1, ?_⟩, c2⟩
          have h3 := hb.1.2
          rw [← c3, show ((r + 2 : Nat) : Int) = (r : Int) + 2 by omega, Int.add_emod_self] at h3
          exact h3
        have hd : Reg r n (m + 3) (dn r b 0) := by
          refine ⟨isTile_dn (by omega) hb.1, ?_⟩
          have := gap_dn (j := 0) hr hb.2
          exact this.mono (by omega)
        have hs : sum r c = sum r (dn r b 0) := by
          have : sum r b = sum r (dn r b 0) + (r + 2) := by
            rw [← sum_eps (show 0 < r by omega), ← sum_add]
            exact sum_congr fun i _ => by simp only [dn]; omega
          omega
        have h4 : Conn r (up r) (Reg r n (m + 3 - 3)) c (dn r b 0) :=
          conn_same_sum hr hd _ c ⟨hc.1, hc.2.mono (by omega)⟩ hs (toN _)
        rw [show m + 3 - 3 = m by omega] at h4
        have h5 := (ih c hc (by omega)).trans h4
        have h6 := Conn.upS (r := r) (j := 0) h5 (by omega) (by rw [up_dn]; exact weak (by omega) hb)
        rwa [up_dn] at h6
  exact fun b hb => key _ b hb (toN _)

end Flash
