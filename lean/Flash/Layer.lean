import Flash.Words
import Flash.Many
/-!
# Counting: the whole layer, and the words that the construction may miss
-/
namespace Flash

/-- All words of length `n` and weight `w`. -/
def words : Nat → Nat → List Word
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (words n 0).map (false :: ·)
  | n + 1, k + 1 => (words n k).map (true :: ·) ++ (words n (k + 1)).map (false :: ·)

theorem length_words : ∀ n w, (words n w).length = choose n w
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    simp only [words, List.length_map]; rw [length_words n 0]; cases n <;> rfl
  | n + 1, k + 1 => by
    simp only [words, List.length_append, List.length_map]
    rw [length_words n k, length_words n (k + 1)]; rfl

theorem mem_words : ∀ {n w : Nat} {a : Word}, a ∈ words n w ↔ IsWord n w a := by
  intro n
  induction n with
  | zero =>
    intro w a
    cases w with
    | zero =>
      simp only [words, List.mem_singleton, IsWord]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
    | succ w =>
      simp only [words, List.not_mem_nil, IsWord, false_iff]
      rintro ⟨h, h'⟩
      rw [List.eq_nil_of_length_eq_zero h] at h'; simp at h'
  | succ n ih =>
    intro w a
    cases a with
    | nil =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases w <;> simp [words] at h
      · have := h.1; simp at this
    | cons x a =>
      cases w with
      | zero => cases x <;> simp [words, ih, IsWord]
      | succ w => cases x <;> simp [words, ih, IsWord]

theorem nodup_words : ∀ n w, (words n w).Nodup
  | 0, 0 => by simp [words]
  | 0, _ + 1 => by simp [words]
  | n + 1, 0 => nodup_map (nodup_words n 0) fun x _ y _ h => by simpa using h
  | n + 1, k + 1 => by
    refine nodup_append.2 ⟨nodup_map (nodup_words n k) fun x _ y _ h => by simpa using h,
      nodup_map (nodup_words n (k + 1)) fun x _ y _ h => by simpa using h, ?_⟩
    intro a ha b hb e
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
    simp at e

/-- `choose n w` is the number of words of length `n` and weight `w`. -/
theorem choose_counts (n w : Nat) :
    ∃ L : List Word, L.Nodup ∧ (∀ a, a ∈ L ↔ IsWord n w a) ∧ L.length = choose n w :=
  ⟨words n w, nodup_words n w, fun _ => mem_words, length_words n w⟩

/-- The increasing list of the ones of a word. -/
theorem exists_positions {n w : Nat} {a : Word} (h : IsWord n w a) :
    ∃ p : Nat → Nat, (∀ i j, i < j → j < w → p i < p j) ∧ (∀ i, i < w → p i < n) ∧
      ∀ c, a[c]? = some true ↔ ∃ i, i < w ∧ p i = c := by
  obtain ⟨h1, h2⟩ := h
  let L := (List.range n).filter fun c => a[c]?.getD false
  have hs : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hl : L.length = w := by
    have e : a = (List.range n).map fun c => a[c]?.getD false := by
      apply List.ext_getElem?
      intro c
      by_cases hc : c < n
      · simp [hc, h1]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [← h2, e, List.count, List.countP_map, List.countP_eq_length_filter]
    refine congrArg List.length (List.filter_congr fun c hc => ?_)
    rw [List.mem_range] at hc
    simp [hc, h1]
  have hg : ∀ i, (hi : i < w) → L[i]? = some (L[i]'(by omega)) := fun i hi => List.getElem?_eq_getElem _
  have hm : ∀ c, c ∈ L ↔ a[c]? = some true := by
    intro c
    simp only [L, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hc, h⟩
      rw [List.getElem?_eq_getElem (by omega)] at h ⊢
      simpa using h
    · intro h
      have := (List.getElem?_eq_some_iff.1 h).1
      exact ⟨by omega, by rw [h]; rfl⟩
  refine ⟨fun i => L[i]?.getD 0, ?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [hg i (by omega), hg j hj, Option.getD_some]
    exact List.pairwise_iff_getElem.1 hs i j (by omega) (by omega) hij
  · intro i hi
    simp only [hg i hi, Option.getD_some]
    have : L[i]'(by omega) ∈ L := List.getElem_mem _
    exact List.mem_range.1 (List.mem_filter.1 this).1
  · intro c
    rw [← hm, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, by omega, by simp only [hg i (by omega), Option.getD_some]; exact e⟩
    · rintro ⟨i, hi, e⟩
      simp only [hg i hi, Option.getD_some] at e
      exact ⟨i, by omega, e⟩

theorem exists_min (g : Nat → Int) : ∀ w, 0 < w → ∃ i, i < w ∧ ∀ j, j < w → g i ≤ g j := by
  intro w
  induction w with
  | zero => intro h; omega
  | succ w ih =>
    intro _
    by_cases hw : w = 0
    · subst hw; exact ⟨0, by omega, fun j hj => by rw [show j = 0 by omega]; exact Int.le_refl _⟩
    · obtain ⟨i, hi, h⟩ := ih (by omega)
      by_cases c : g i ≤ g w
      · refine ⟨i, by omega, fun j hj => ?_⟩
        by_cases e : j = w
        · exact e ▸ c
        · exact h j (by omega)
      · refine ⟨w, by omega, fun j hj => ?_⟩
        by_cases e : j = w
        · exact e ▸ Int.le_refl _
        · have := h j (by omega); omega

/-- Every word, seen from a token with least backward gap `z`. -/
theorem exists_anchor {n w : Nat} (hw : 2 ≤ w) {a : Word} (h : IsWord n w a) :
    ∃ (A : Nat) (t : Vec) (z : Int), A < n ∧ t 0 = 0 ∧ t (w - 1) = n - z ∧ 1 ≤ z ∧
      (∀ i, i + 1 < w → t i + z ≤ t (i + 1)) ∧ a = word n w (fun i => A + t i) := by
  classical
  obtain ⟨p, p1, p2, p3⟩ := exists_positions h
  -- positions over two periods
  let P : Vec := fun i => if i < w then (p i : Int) else p (i - w) + n
  obtain ⟨k, hk, hmin⟩ := exists_min (fun i => P (i + 1) - P i) w (by omega)
  -- the gap between `P k` and `P (k+1)` is least; the anchor is token `k + 1`
  have mono : ∀ i, i + 1 < 2 * w → P i < P (i + 1) := by
    intro i hi
    simp only [P]
    by_cases a : i + 1 < w
    · rw [if_pos (by omega), if_pos a]; have := p1 i (i + 1) (by omega) a; omega
    · by_cases b : i < w
      · rw [if_pos b, if_neg a, show i + 1 - w = 0 by omega]; have := p2 i b; omega
      · rw [if_neg b, if_neg a]; have := p1 (i - w) (i + 1 - w) (by omega) (by omega); omega
  have gapP : ∀ i, i + 1 < 2 * w → P (k + 1) - P k ≤ P (i + 1) - P i := by
    intro i hi
    by_cases a : i < w
    · exact hmin i a
    · have := hmin (i - w) (by omega)
      have e : P (i + 1) - P i = P (i - w + 1) - P (i - w) := by
        simp only [P]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
          show i + 1 - w = i - w + 1 by omega]
        omega
      rw [e]; exact this
  have pw : P (k + w) = P k + n := by
    simp only [P]; rw [if_neg (by omega), if_pos hk, show k + w - w = k by omega]
  have hP : ∀ i, i < 2 * w → ∃ j, j < w ∧ P i % n = p j := by
    intro i hi
    simp only [P]
    by_cases a : i < w
    · rw [if_pos a]
      have := p2 i a
      exact ⟨i, a, Int.emod_eq_of_lt (by omega) (by omega)⟩
    · rw [if_neg a]
      have := p2 (i - w) (by omega)
      exact ⟨i - w, by omega, by rw [Int.add_emod_self]; exact Int.emod_eq_of_lt (by omega) (by omega)⟩
  obtain ⟨j₀, hj₀, hA⟩ := hP (k + 1) (by omega)
  refine ⟨p j₀, fun i => P (k + 1 + i) - P (k + 1), P (k + 1) - P k, p2 j₀ hj₀, by simp, ?_, ?_, ?_, ?_⟩
  · simp only; rw [show k + 1 + (w - 1) = k + w by omega, pw]; omega
  · have := mono k (by omega); omega
  · intro i hi
    have := gapP (k + 1 + i) (by omega)
    simp only
    rw [show k + 1 + (i + 1) = k + 1 + i + 1 by omega]; omega
  · have hn : 0 < n := by have := p2 j₀ hj₀; omega
    have cong : word n w (fun i => p j₀ + (P (k + 1 + i) - P (k + 1))) =
        word n w (fun i => P (k + 1 + i)) := by
      refine word_congr fun i _ => ?_
      rw [← hA, Int.emod_add_emod]; congr 1; omega
    rw [cong]
    apply List.ext_getElem?
    intro c
    by_cases hc : c < n
    · rw [get_word hc]
      have hac : c < a.length := by rw [h.1]; exact hc
      have key : a[c]? = some true ↔ ∃ i, i < w ∧ P (k + 1 + i) % n = c := by
        rw [p3]
        constructor
        · rintro ⟨i, hi, e⟩
          have b := p2 i hi
          by_cases d : k + 1 ≤ i
          · refine ⟨i - (k + 1), by omega, ?_⟩
            rw [show k + 1 + (i - (k + 1)) = i by omega]
            simp only [P]; rw [if_pos hi, Int.emod_eq_of_lt (by omega) (by omega), e]
          · refine ⟨i + w - (k + 1), by omega, ?_⟩
            rw [show k + 1 + (i + w - (k + 1)) = i + w by omega]
            simp only [P]
            rw [if_neg (by omega), show i + w - w = i by omega, Int.add_emod_self,
              Int.emod_eq_of_lt (by omega) (by omega), e]
        · rintro ⟨i, hi, e⟩
          obtain ⟨j, hj, e'⟩ := hP (k + 1 + i) (by omega)
          exact ⟨j, hj, by omega⟩
      rw [List.getElem?_eq_getElem hac] at key ⊢
      simp only [Option.some.injEq] at key ⊢
      rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact key
    · rw [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by rw [length_word]; omega)]

/-- Token positions from the gap `z` and the middle tokens. -/
def mk (r n : Nat) (v : Vec) (z : Int) : Vec := fun i =>
  if i = 0 then 0 else if i ≤ r then v (i - 1) else n - z

/-- Decoding of a missed word from `r + 1` numbers below `n` and one of `K + 7 (r + 1)` cases. -/
def dec (r n K : Nat) (κ : Nat) (v : Vec) : Vec :=
  if κ < K then mk r n v (κ + 1)
  else if (κ - K) / 7 < r then
    mk r n v (mk r n v 0 ((κ - K) / 7 + 1) - mk r n v 0 ((κ - K) / 7) - ((κ - K) % 7 : Nat))
  else mk r n (fun i => if i = r - 1 then n - 2 * v (r - 1) - ((κ - K) % 7 : Nat) else v i) (v (r - 1))

/-- The list of words that the construction may miss (with repetitions). -/
noncomputable def missed (r n K : Nat) : List Word :=
  (List.range (K + 7 * (r + 1))).flatMap fun κ => (List.range n).flatMap fun (A : Nat) =>
    (vecs n r).map fun v => word n (r + 2) (fun i => A + dec r n K κ v i)

theorem length_missed (r n K : Nat) : (missed r n K).length = (K + 7 * (r + 1)) * n ^ (r + 1) := by
  unfold missed
  rw [length_flatMap_const (k := n * n ^ r), List.length_range, Nat.pow_succ, Nat.mul_comm (n ^ r) n]
  intro κ _
  rw [length_flatMap_const (k := n ^ r), List.length_range]
  intro A _
  rw [List.length_map, length_vecs]

/-- **Every missed word is counted**: if the least gap is at most `K`, or another gap is within 6
of it, the word is in the list. -/
theorem mem_missed {r n K : Nat} (hr : 2 ≤ r) {A : Nat} {t : Vec} {z : Int} (hA : A < n)
    (t0 : t 0 = 0) (t1 : t (r + 1) = n - z) (hz : 1 ≤ z)
    (hg : ∀ i, i + 1 < r + 2 → t i + z ≤ t (i + 1))
    (bad : z ≤ K ∨ ∃ i, i + 1 < r + 2 ∧ t (i + 1) ≤ t i + z + 6) :
    word n (r + 2) (fun i => A + t i) ∈ missed r n K := by
  have cf : Conf n (r + 2) t := ⟨fun i hi => by have := hg i hi; omega, by
    rw [show r + 2 - 1 = r + 1 by omega, t1, t0]; omega⟩
  have bd : ∀ i, i < r + 2 → 0 ≤ t i ∧ t i < n := by
    intro i hi
    have a := cf.le (Nat.zero_le i) hi
    have b := cf.le (show i ≤ r + 1 by omega) (by omega)
    omega
  have hzn : z < n := by
    have := cf.lt (show 0 < r + 1 by omega) (by omega); omega
  let y : Vec := fun i => if i < r then t (i + 1) else 0
  have hy : y ∈ vecs n r := mem_vecs (fun i hi => by
    simp only [y, if_pos hi]; exact bd _ (by omega)) (fun i hi => by
    simp only [y, if_neg (Nat.not_lt.2 hi)])
  have mky : ∀ z' i, i ≤ r → mk r n y z' i = t i := by
    intro z' i hi
    unfold mk
    by_cases h : i = 0
    · rw [if_pos h, h, t0]
    · rw [if_neg h, if_pos hi]; simp only [y]; rw [if_pos (by omega), show i - 1 + 1 = i by omega]
  have mkz : ∀ v z', mk r n v z' (r + 1) = n - z' := by
    intro v z'; unfold mk; rw [if_neg (by omega), if_neg (by omega)]
  have fin : ∀ κ v, κ < K + 7 * (r + 1) → v ∈ vecs n r → (∀ i, i < r + 2 → dec r n K κ v i = t i) →
      word n (r + 2) (fun i => A + t i) ∈ missed r n K := by
    intro κ v h1 h2 h3
    refine List.mem_flatMap.2 ⟨κ, List.mem_range.2 h1, List.mem_flatMap.2 ⟨A, List.mem_range.2 hA,
      List.mem_map.2 ⟨v, h2, word_congr fun i hi => ?_⟩⟩⟩
    rw [h3 i hi]
  by_cases c0 : z ≤ K
  · refine fin (z.toNat - 1) y (by omega) hy fun i hi => ?_
    unfold dec
    rw [if_pos (by omega)]
    by_cases h : i = r + 1
    · rw [h, mkz, t1]; omega
    · exact mky _ i (by omega)
  · obtain ⟨i₀, h1, h2⟩ := bad.resolve_left c0
    have h3 := hg i₀ h1
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t (i₀ + 1) - t i₀ - z by omega)
    have q1 : (K + 7 * i₀ + c - K) / 7 = i₀ := by omega
    have q2 : (K + 7 * i₀ + c - K) % 7 = c := by omega
    by_cases hi₀ : i₀ < r
    · refine fin (K + 7 * i₀ + c) y (by omega) hy fun i hi => ?_
      unfold dec
      rw [if_neg (by omega), q1, q2, if_pos hi₀, mky 0 (i₀ + 1) (by omega), mky 0 i₀ (by omega)]
      by_cases h : i = r + 1
      · rw [h, mkz, t1]; omega
      · exact mky _ i (by omega)
    · have e : i₀ = r := by omega
      subst e
      refine fin (K + 7 * i₀ + c) (fun i => if i = i₀ - 1 then z else y i) (by omega) ?_ fun i hi => ?_
      · refine mem_vecs (fun i hi => ?_) fun i hi => ?_
        · by_cases h : i = i₀ - 1
          · simp only [if_pos h]; omega
          · simp only [if_neg h, y, if_pos hi]; exact bd _ (by omega)
        · simp only [if_neg (show ¬ i = i₀ - 1 by omega), y, if_neg (Nat.not_lt.2 hi)]
      · unfold dec
        rw [if_neg (by omega), q1, q2, if_neg (by omega)]
        simp only [if_true]
        by_cases h : i = i₀ + 1
        · rw [h, mkz, t1]
        · by_cases h0 : i = 0
          · unfold mk; rw [if_pos h0, h0, t0]
          · unfold mk
            rw [if_neg h0, if_pos (by omega)]
            by_cases h4 : i = i₀
            · simp only; rw [if_pos (by omega), h4]; omega
            · simp only
              rw [if_neg (by omega), if_neg (by omega)]
              simp only [y]
              rw [if_pos (by omega), show i - 1 + 1 = i by omega]

end Flash
