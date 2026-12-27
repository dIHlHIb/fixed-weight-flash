import Flash.Orbit
import Flash.Layer
import Flash.Binomial
/-!
# Main results

Everything needed to read the statements is in `Flash/Statement.lean`: `Word`, `IsWord`, `Push`,
`IsCode`, `Balanced`, `RotationClosed`, `choose`, `fact`, `LargeCode`. The constants `paperC` and
`paperN0` are defined in `Flash/Binomial.lean`.
-/
namespace Flash

/-- The deepest level a tile allows. -/
theorem exists_bottom {r n : Nat} {t : Vec} (h : Gap r n t 3) :
    ∃ Z : Nat, Gap r n t (Z + 3) ∧ ¬ Gap r n t (Z + 4) := by
  refine Classical.byContradiction fun hn => ?_
  have all : ∀ Z : Nat, Gap r n t (Z + 3) := by
    intro Z
    induction Z with
    | zero => exact h
    | succ Z ih =>
      refine Classical.byContradiction fun k => hn ⟨Z, ih, fun g => k ?_⟩
      exact g.mono (by omega)
  have h1 := (all (t 0).toNat).1
  omega

/-- The construction in terms of `r = w - 2`. -/
theorem construct {r n : Nat} (hr : 2 ≤ r)
    (hn : 2 * ((r + 2) * (3 * r + 12) + 2 * ((r + 2) * (r + 2)) + (r + 2)) ≤ n) :
    ∃ (G : List Word) (src : List Nat), IsCode n (r + 2) G src ∧ RotationClosed G ∧
      ∀ a, IsWord n (r + 2) a → a ∈ G ∨ a ∈ missed r n (3 * r + 6) := by
  have n2 : 2 ≤ n := by omega
  let m : Int := 3 * r + 6
  have hm : ((3 * r + 12 : Nat) : Int) = m + 6 := by simp only [m]; omega
  -- the tiles and their tree
  obtain ⟨L, L1, L2, L3⟩ := many_tiles hr (3 * r + 12) hn
  rw [hm] at L3
  have hL0 : 0 < L.length := by omega
  obtain ⟨t₀, ht₀, hconn⟩ := conn_all hr (show 0 ≤ m by simp only [m]; omega) (L3 _ (List.getElem_mem hL0))
  have ht₀' : Reg r n m t₀ := ⟨ht₀.1, ht₀.2.mono (by omega)⟩
  obtain ⟨T, E, grow, hT⟩ := exists_grow (r := r) (up := up r) ht₀' (vecs (n + 4) r)
    fun t ht => reg_mem_vecs hr (by simp only [m]; omega) ht
  obtain ⟨T1, _, T3, T4⟩ := grow.reg ht₀'
  have hE : ∀ t j, E t j → j < r := fun t j h => (T4 t j h).2.2
  have hTn : n ≤ T.length := by
    rw [← L2]; exact nodup_length_le L1 fun b hb => hT b (hconn b (L3 b hb))
  -- the bottoms
  have exZ : ∀ t : Vec, ∃ Z : Nat, Reg r n m t → Gap r n t (Z + 3) ∧ ¬ Gap r n t (Z + 4) := by
    intro t
    by_cases h : Reg r n m t
    · obtain ⟨Z, hZ⟩ := exists_bottom (h.2.mono (show (3 : Int) ≤ m by simp only [m]; omega))
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun k => absurd k h⟩
  obtain ⟨Z₀, hZ₀⟩ := Classical.axiomOfChoice exZ
  have deep : ∀ t, Reg r n m t → 3 * r + 3 ≤ Z₀ t := by
    intro t ht
    refine Classical.byContradiction fun h => (hZ₀ t ht).2 (ht.2.mono ?_)
    simp only [m]; omega
  -- the cycle for all admissible bottoms
  have cyc : ∀ Z : Vec → Nat, (∀ t, Z t ≤ Z₀ t ∧ Z₀ t ≤ Z t + 1) →
      Seg (nxt r (up r) (dn r) E Z) (nxt r (up r) (dn r) E Z ⟨t₀, r + 1, 1⟩) ⟨t₀, r + 1, 1⟩
        (Used r E Z (· ∈ T)) := by
    intro Z hZ
    refine grow.cycle ht₀' hr (up_dn r) (dn_up r) (fun t ht => ?_) _ ?_
    · have := deep t ht; have := hZ t; omega
    · exact ⟨(grow.reg ht₀').2.1, Nat.le_refl _, .inl ⟨rfl, by simp only; omega⟩⟩
  have orb := fun Z (hZ : ∀ t, Z t ≤ Z₀ t ∧ Z₀ t ≤ Z t + 1) =>
    orbit (n := n) hr n2 hE (T := (· ∈ T)) (Z := Z)
      (fun t ht => by have := deep t (T3 t ht); have := hZ t; omega)
      (fun t ht => (hZ₀ t (T3 t ht)).1.mono (by have := hZ t; omega))
      (fun t ht => (T3 t ht).1) (cyc Z hZ)
  -- tuning
  have self : ∀ t, Z₀ t ≤ Z₀ t ∧ Z₀ t ≤ Z₀ t + 1 := fun t => ⟨Nat.le_refl _, Nat.le_succ _⟩
  obtain ⟨l₀, _, nl₀, ml₀⟩ := cyc Z₀ self
  obtain ⟨s₀, hs₀, len₀, _⟩ := orb Z₀ self
  have e₀ := len₀ l₀ nl₀ ml₀
  have hd : (s₀ - 1) % n < n := Nat.mod_lt _ (by omega)
  obtain ⟨Z, hZ, _, htune⟩ := tune hr T1 hE (Z := Z₀) (fun t ht => deep t (T3 t ht))
    (fun Z' hZ' => by obtain ⟨l, _, h1, h2⟩ := cyc Z' hZ'; exact ⟨l, h1, h2⟩) nl₀ ml₀
    ((s₀ - 1) % n) (by omega)
  obtain ⟨l, _, nl, ml⟩ := cyc Z hZ
  obtain ⟨s, _, len, code⟩ := orb Z hZ
  have e₁ := htune l nl ml
  rw [e₀, len l nl ml, ← Nat.mul_add] at e₁
  have e₂ : s₀ = s + (s₀ - 1) % n := Nat.eq_of_mul_eq_mul_left (by omega) e₁
  have hmod : s % n = 1 % n := by
    have e₃ := Nat.div_add_mod (s₀ - 1) n
    have e₄ : s = 1 + n * ((s₀ - 1) / n) := by omega
    rw [e₄, Nat.add_mul_mod_self_left]
  obtain ⟨G, src, hG, mG⟩ := code hmod
  refine ⟨G, src, hG, ?_, ?_⟩
  · intro a ha t
    obtain ⟨p, hp, B, rfl⟩ := (mG a).1 ha
    rw [word_rotate]
    exact (mG _).2 ⟨p, hp, B - t, word_congr fun i _ => by congr 1; omega⟩
  -- coverage
  · intro a ha
    obtain ⟨A, t, z, hA, h0, h1, hz, hg, rfl⟩ := exists_anchor (by omega) ha
    rw [show r + 2 - 1 = r + 1 by omega] at h1
    by_cases bad : z ≤ (3 * r + 6 : Nat) ∨ ∃ i, i + 1 < r + 2 ∧ t (i + 1) ≤ t i + z + 6
    · exact .inr (mem_missed hr hA h0 h1 hz hg bad)
    · refine .inl ((mG _).2 ?_)
      have b1 : ((3 * r + 6 : Nat) : Int) < z := Classical.byContradiction fun h => bad (.inl (by omega))
      have b2 : ∀ i, i + 1 < r + 2 → t i + z + 7 ≤ t (i + 1) := fun i hi =>
        Classical.byContradiction fun h => bad (.inr ⟨i, hi, by omega⟩)
      obtain ⟨p, p1, p2, p3, p4⟩ := exists_site hr (fun i => t (i + 1)) z.toNat
      have hpz : (p.z : Int) = z := by omega
      -- the tile of the word
      have near : ∀ i, i < r → t (i + 1) - 1 ≤ p.t i ∧ p.t i ≤ t (i + 1) + 1 ∧
          (i ≠ 0 → p.t i ≤ t (i + 1)) ∧ (p.l = r + 1 → t (i + 1) ≤ p.t i) ∧
          (p.l ≠ r + 1 → p.t i ≤ t (i + 1)) := by
        intro i hi
        have e := p4 i hi
        have o := off_01 r p.z p.l i
        unfold site at e
        by_cases hl : p.l = r + 1
        · rw [if_pos hl] at e
          by_cases hi0 : i = 0
          · rw [if_pos hi0] at e; omega
          · rw [if_neg hi0] at e; omega
        · rw [if_neg hl] at e; omega
      have gap : Gap r n p.t (z + 5) := by
        refine ⟨?_, fun i hi => ?_, ?_⟩
        · have := near 0 (by omega); have := b2 0 (by omega); rw [Nat.zero_add] at *; omega
        · have := near i (by omega); have := near (i + 1) hi; have := b2 (i + 1) (by omega); omega
        · have c1 := near (r - 1) (by omega)
          have c2 := b2 r (by omega)
          rw [show r - 1 + 1 = r by omega] at c1
          omega
      have reg : Reg r n (m + 6) p.t := ⟨p3, gap.mono (by simp only [m]; omega)⟩
      have inT : p.t ∈ T := hT _ (hconn _ reg)
      have hbot : z + 1 ≤ Z p.t := by
        have c1 := (hZ₀ _ (T3 _ inT)).2
        have c2 := hZ p.t
        refine Classical.byContradiction fun h => c1 (gap.mono ?_)
        omega
      refine ⟨p, ⟨inT, by omega, ?_⟩, A, word_congr fun i hi => ?_⟩
      · by_cases hl : p.l = r + 1
        · exact .inl ⟨hl, by omega⟩
        · refine .inr ⟨by omega, by omega, by omega, ?_⟩
          rintro (⟨_, h⟩ | ⟨_, _, _, h⟩)
          · have := hE _ _ h; omega
          · have := hE _ _ h; omega
      · congr 2
        unfold tok
        by_cases hi0 : i = 0
        · rw [if_pos hi0, hi0, h0]
        · rw [if_neg hi0]
          by_cases hir : i ≤ r
          · rw [if_pos hir, p4 _ (by omega), show i - 1 + 1 = i by omega]
          · rw [if_neg hir, show i = r + 1 by omega, h1, hpz]

/-- **Main theorem.** For every weight `w ≥ 4` and every length `n ≥ 10 w² + 14 w` there is a
cyclic code `G` of words of length `n` and weight `w`, each step (also the closing one) one push
`10 → 01`, with `N(n,w) - 10 w n^(w-1) ≤ |G| ≤ N(n,w)`, where `N(n,w) = choose n w` is the number
of all words. Every cell is the source of exactly `|G| / n` pushes, and `G` is closed under
rotation. -/
theorem main (w n : Nat) (hw : 4 ≤ w) (hn : 10 * w ^ 2 + 14 * w ≤ n) : LargeCode n w (10 * w) := by
  obtain ⟨r, rfl⟩ : ∃ r, w = r + 2 := ⟨w - 2, by omega⟩
  obtain ⟨G, src, h1, h2, h3⟩ := construct (r := r) (n := n) (by omega) (by
    refine Nat.le_trans (Nat.le_of_eq ?_) hn
    rw [show 3 * r + 12 = 3 * (r + 2) + 6 by omega, Nat.pow_two, Nat.mul_add (r + 2),
      Nat.mul_left_comm (r + 2) 3]
    omega)
  have hn2 : 2 ≤ n := by omega
  refine ⟨G, src, h1, balanced hn2 h1, h2, ?_, ?_⟩
  · rw [← length_words]
    exact nodup_length_le h1.distinct fun a ha => mem_words.2 (h1.layer a ha)
  · have := nodup_length_le (m := G ++ missed r n (3 * r + 6)) (nodup_words n (r + 2)) fun a ha =>
      List.mem_append.2 (h3 a (mem_words.1 ha))
    rw [length_words, List.length_append, length_missed] at this
    refine Nat.le_trans this (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul_right _ (by omega)

/-- **Theorem 1 of the paper, with quantifiers**: for each `w ≥ 4` there are `C` and `n₀`, depending
only on `w`, such that for every `n ≥ n₀` such a code exists. -/
theorem theorem1 : ∀ w, 4 ≤ w → ∃ C n₀ : Nat, ∀ n, n₀ ≤ n → LargeCode n w C :=
  fun w hw => ⟨10 * w, 10 * w ^ 2 + 14 * w, fun n hn => main w n hw hn⟩

theorem LargeCode.mono {n w C C' : Nat} (h : LargeCode n w C) (hC : C ≤ C') : LargeCode n w C' := by
  obtain ⟨G, src, h1, h2, h3, h4, h5⟩ := h
  exact ⟨G, src, h1, h2, h3, h4, Nat.le_trans h5 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)⟩

/-- Theorem 1 with the literal constants of Section 6 of the paper. -/
theorem paper_constants (w n : Nat) (hw : 4 ≤ w) (hn : paperN0 w ≤ n) : LargeCode n w (paperC w) := by
  have h1 := paperC_ge w
  have h2 := paperN0_ge w
  have h3 : w * 10 ≤ w * (128 * w + 100) := Nat.mul_le_mul_left _ (by omega)
  have h4 : w * (10 * w + 14) ≤ w * (128 * w + 100) := Nat.mul_le_mul_left _ (by omega)
  refine (main w n hw ?_).mono (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm] at h4
  rw [Nat.pow_two]; omega

/-- **Relative loss `O_w(1/n)`**: `|G| / N(n,w) ≥ 1 - c / n` with `c = 10 w 2^w w!`, written without
division. -/
theorem efficiency (w n : Nat) (hw : 4 ≤ w) (hn : 10 * w ^ 2 + 14 * w ≤ n) :
    ∃ (G : List Word) (src : List Nat), IsCode n w G src ∧ Balanced n G src ∧ RotationClosed G ∧
      n * choose n w ≤ n * G.length + 10 * w * 2 ^ w * fact w * choose n w := by
  obtain ⟨G, src, h1, h2, h3, _, h5⟩ := main w n hw hn
  refine ⟨G, src, h1, h2, h3, ?_⟩
  have h6 := Nat.mul_le_mul_left n h5
  have h7 := pow_le_choose (n := n) w (by omega)
  have h8 : n * (10 * w * n ^ (w - 1)) = 10 * w * n ^ w := by
    have e : n ^ w = n ^ (w - 1) * n := by rw [← Nat.pow_succ, show (w - 1).succ = w by omega]
    rw [e, Nat.mul_left_comm, Nat.mul_comm n]
  rw [Nat.mul_add, h8] at h6
  refine Nat.le_trans h6 (Nat.add_le_add_left ?_ _)
  have h9 := Nat.mul_le_mul_left (10 * w) h7
  simpa only [Nat.mul_assoc] using h9

/-- **Efficiency tends to one**: for every weight `w ≥ 4` and every `q ≥ 1`, for all large `n` some
cyclic code contains at least the fraction `1 - 1/q` of all words of length `n` and weight `w`. -/
theorem efficiency_tends_to_one (w : Nat) (hw : 4 ≤ w) (q : Nat) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ (G : List Word) (src : List Nat), IsCode n w G src ∧
      q * choose n w ≤ q * G.length + choose n w := by
  refine ⟨10 * w ^ 2 + 14 * w + q * (10 * w * 2 ^ w * fact w), fun n hn => ?_⟩
  obtain ⟨G, src, h1, _, _, h⟩ := efficiency w n hw (by omega)
  refine ⟨G, src, h1, ?_⟩
  have hn0 : 0 < n := by omega
  generalize 10 * w * 2 ^ w * fact w = c at *
  refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
  have k1 := Nat.mul_le_mul_left q h
  have k2 : q * c * choose n w ≤ n * choose n w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add] at k1 ⊢
  rw [Nat.mul_left_comm n q, Nat.mul_left_comm n q]
  rw [← Nat.mul_assoc q c] at k1
  omega

end Flash
