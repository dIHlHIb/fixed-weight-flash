import Flash.Statement
import Flash.Geometry
/-!
# From token positions to words of bits

`word n w P` is the word of length `n` whose ones are the cells `P 0, …, P (w-1)` modulo `n`.
-/
namespace Flash

open Classical in
noncomputable def word (n w : Nat) (P : Vec) : Word :=
  (List.range n).map fun (c : Nat) => decide (∃ i, i < w ∧ P i % (n : Int) = (c : Int))

theorem length_word (n w : Nat) (P : Vec) : (word n w P).length = n := by simp [word]

open Classical in
theorem get_word {n w : Nat} {P : Vec} {c : Nat} (hc : c < n) :
    (word n w P)[c]? = some (decide (∃ i, i < w ∧ P i % (n : Int) = (c : Int))) := by
  simp [word, hc]

/-- Increasing token positions inside one period. -/
def Conf (n w : Nat) (P : Vec) : Prop := (∀ i, i + 1 < w → P i < P (i + 1)) ∧ P (w - 1) < P 0 + n

theorem Conf.mono {n w : Nat} {P : Vec} (h : Conf n w P) : ∀ k i, i + k + 1 < w → P i < P (i + k + 1) := by
  intro k
  induction k with
  | zero => exact fun i hi => h.1 i hi
  | succ k ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := h.1 (i + k + 1) (by omega)
    rw [show i + (k + 1) + 1 = i + k + 1 + 1 by omega]; omega

theorem Conf.lt {n w : Nat} {P : Vec} (h : Conf n w P) {i j : Nat} (hij : i < j) (hj : j < w) :
    P i < P j := by
  have := h.mono (j - i - 1) i (by omega)
  rwa [show i + (j - i - 1) + 1 = j by omega] at this

theorem Conf.le {n w : Nat} {P : Vec} (h : Conf n w P) {i j : Nat} (hij : i ≤ j) (hj : j < w) :
    P i ≤ P j := by
  rcases Nat.lt_or_eq_of_le hij with e | e
  · exact Int.le_of_lt (h.lt e hj)
  · rw [e]; exact Int.le_refl _

theorem Conf.near {n w : Nat} {P : Vec} (h : Conf n w P) {i j : Nat} (hi : i < w) (hj : j < w) :
    P i < P j + n := by
  have h1 := h.le (show i ≤ w - 1 by omega) (by omega)
  have h2 := h.le (Nat.zero_le j) hj
  have := h.2; omega

/-- Integers less than `n` apart and equal modulo `n` are equal. -/
theorem eq_of_mod {n : Nat} {x y : Int} (h : x % n = y % n) (h1 : x < y + n) (h2 : y < x + n) :
    x = y := by
  have h3 : (x - y) % n = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h
  have h4 := Int.emod_add_ediv (x - y) n
  rw [h3] at h4
  have := euclid0 h4 (by omega) (by omega)
  omega
where
  euclid0 {n q d : Int} (h : 0 + n * q = d) (h1 : -n < d) (h2 : d < n) : d = 0 := by
    have hn : 0 < n := by omega
    rcases Int.lt_trichotomy q 0 with k | k | k
    · have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (Int.le_of_lt hn); omega
    · subst k; simp at h; omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (Int.le_of_lt hn); omega

theorem Conf.inj {n w : Nat} {P : Vec} (h : Conf n w P) {i j : Nat} (hi : i < w) (hj : j < w)
    (e : P i % n = P j % n) : i = j := by
  have := eq_of_mod e (h.near hi hj) (h.near hj hi)
  rcases Nat.lt_trichotomy i j with k | k | k
  · have := h.lt k hj; omega
  · exact k
  · have := h.lt k hi; omega

theorem cell_lt {n : Nat} (hn : 0 < n) (x : Int) : (x % n).toNat < n := by
  have := Int.emod_lt_of_pos x (show (0 : Int) < n by omega); omega

theorem cell_eq {n : Nat} (hn : 0 < n) (x : Int) : ((x % n).toNat : Int) = x % n := by
  have := Int.emod_nonneg x (show (n : Int) ≠ 0 by omega); omega

/-- The word has `w` ones. -/
theorem word_isWord {n w : Nat} (hn : 0 < n) {P : Vec} (h : Conf n w P) : IsWord n w (word n w P) := by
  classical
  refine ⟨length_word _ _ _, ?_⟩
  have h1 : (word n w P).count true =
      ((List.range n).filter fun (c : Nat) => decide (∃ i, i < w ∧ P i % (n : Int) = (c : Int))).length := by
    unfold word
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro x _
    simp
  let L := (List.range w).map fun i => (P i % n).toNat
  have hL : L.Nodup := nodup_map (nodup_range w) fun x hx y hy e => by
    have e' : P x % n = P y % n := by
      have := cell_eq hn (P x); have := cell_eq hn (P y); omega
    exact h.inj (List.mem_range.1 hx) (List.mem_range.1 hy) e'
  rw [h1, nodup_length_eq (m := L) ((nodup_range n).sublist (List.filter_sublist)) hL]
  · simp [L]
  · intro c
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, L, List.mem_map]
    constructor
    · rintro ⟨_, i, hi, e⟩; exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, e⟩
      have h2 := cell_lt hn (P i)
      have h3 := cell_eq hn (P i)
      exact ⟨by omega, i, hi, by omega⟩

/-- Moving one token one cell forward is a push. -/
theorem word_push {n w : Nat} (hw : 2 ≤ w) {P Q : Vec} (hP : Conf n w P) (hQ : Conf n w Q) {k : Nat}
    (hk : k < w) (h : ∀ i, i < w → Q i = P i + if i = k then 1 else 0) :
    Push n (P k % n).toNat (word n w P) (word n w Q) := by
  classical
  have hn : 2 ≤ n := by
    have := hP.lt (show 0 < w - 1 by omega) (by omega); have := hP.2; omega
  have c1 := cell_lt (show 0 < n by omega) (P k)
  have c2 := cell_eq (show 0 < n by omega) (P k)
  have c3 : ((((P k % n).toNat + 1) % n : Nat) : Int) = Q k % n := by
    rw [Int.ofNat_emod, Int.natCast_add, c2, h k hk, if_pos rfl, Int.emod_add_emod]; rfl
  have c4 : ((P k % n).toNat + 1) % n < n := Nat.mod_lt _ (by omega)
  have ne : ∀ j, j < w → P j % n ≠ Q k % n := by
    intro j hj e
    by_cases hjk : j = k
    · subst hjk
      have h1 := h j hj
      rw [if_pos rfl] at h1
      have := eq_of_mod e (by omega) (by omega)
      omega
    · have h1 := h j hj
      rw [if_neg hjk, Int.add_zero] at h1
      rw [← h1] at e
      exact hjk (hQ.inj hj hk e)
  refine ⟨c1, ?_, ?_, ?_⟩
  · rw [get_word c1, c2]
    simp only [Option.some.injEq, decide_eq_true_eq]
    exact ⟨k, hk, rfl⟩
  · rw [get_word c4, c3]
    simp only [Option.some.injEq, decide_eq_false_iff_not]
    rintro ⟨j, hj, e⟩
    exact ne j hj e
  · apply List.ext_getElem?
    intro c
    by_cases hc : c < n
    · rw [get_word hc, List.getElem?_set, List.getElem?_set, get_word hc, List.length_set, length_word]
      by_cases a : ((P k % n).toNat + 1) % n = c
      · rw [if_pos a, if_pos (by omega)]
        simp only [Option.some.injEq, decide_eq_true_eq]
        exact ⟨k, hk, by rw [← c3, a]⟩
      · rw [if_neg a]
        by_cases b : (P k % n).toNat = c
        · rw [if_pos b, if_pos (by omega)]
          simp only [Option.some.injEq, decide_eq_false_iff_not]
          rintro ⟨j, hj, e⟩
          have h1 := h j hj
          by_cases hjk : j = k
          · subst hjk; omega
          · rw [if_neg hjk, Int.add_zero] at h1
            rw [h1, ← b, c2] at e
            exact hjk (hP.inj hj hk e)
        · rw [if_neg b]
          simp only [Option.some.injEq, decide_eq_decide]
          constructor
          · rintro ⟨j, hj, e⟩
            have h1 := h j hj
            by_cases hjk : j = k
            · subst hjk; omega
            · rw [if_neg hjk, Int.add_zero] at h1
              exact ⟨j, hj, by rw [← h1]; exact e⟩
          · rintro ⟨j, hj, e⟩
            have h1 := h j hj
            by_cases hjk : j = k
            · subst hjk; omega
            · rw [if_neg hjk, Int.add_zero] at h1
              exact ⟨j, hj, by rw [h1]; exact e⟩
    · rw [List.getElem?_eq_none (by rw [length_word]; omega),
        List.getElem?_eq_none (by rw [List.length_set, List.length_set, length_word]; omega)]

/-- The word depends on the positions modulo `n` only. -/
theorem word_congr {n w : Nat} {P Q : Vec} (h : ∀ i, i < w → P i % n = Q i % n) :
    word n w P = word n w Q := by
  classical
  unfold word
  apply List.map_congr_left
  intro c _
  rw [decide_eq_decide]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← h i hi]; exact e⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [h i hi]; exact e⟩

/-- Equal words have the same tokens modulo `n`. -/
theorem word_eq_iff {n w : Nat} (hn : 0 < n) {P Q : Vec} (h : word n w P = word n w Q) :
    ∀ i, i < w → ∃ j, j < w ∧ P i % n = Q j % n := by
  classical
  intro i hi
  have c1 := cell_lt hn (P i)
  have c2 := cell_eq hn (P i)
  have h1 : (word n w P)[(P i % n).toNat]? = some true := by
    rw [get_word c1, c2]
    simp only [Option.some.injEq, decide_eq_true_eq]
    exact ⟨i, hi, rfl⟩
  rw [h, get_word c1, c2] at h1
  simp only [Option.some.injEq, decide_eq_true_eq] at h1
  obtain ⟨j, hj, e⟩ := h1
  exact ⟨j, hj, e.symm⟩

theorem Cham.conf {n w : Nat} {t : Vec} {z : Int} (h : Cham w n t z) (A : Int) :
    Conf n w (fun i => A + t i) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h.gap i hi; have := h.pos; simp only; omega
  · have := h.last; have := h.zero; have := h.pos; simp only; omega

/-- **A word in chamber form determines its anchor modulo `n` and its relative positions.** -/
theorem word_inj {n w : Nat} (hw : 2 ≤ w) {t t' : Vec} {z z' A A' : Int} (h : Cham w n t z)
    (h' : Cham w n t' z') (e : word n w (fun i => A + t i) = word n w (fun i => A' + t' i)) :
    A % n = A' % n ∧ ∀ i, i < w → t i = t' i := by
  have hn : 0 < n := by
    have a := (h.conf 0).lt (show 0 < w - 1 by omega) (by omega)
    have b := (h.conf 0).2
    simp only at a b; omega
  -- if the anchor of the first word is not the anchor of the second, its gap is larger
  have key : ∀ {t t' : Vec} {z z' A A' : Int}, Cham w n t z → Cham w n t' z' →
      word n w (fun i => A + t i) = word n w (fun i => A' + t' i) → A % n ≠ A' % n → z' < z := by
    intro t t' z z' A A' h h' e ne
    obtain ⟨i, hi, e1⟩ := word_eq_iff hn e 0 (by omega)
    obtain ⟨k, hk, e2⟩ := word_eq_iff hn e (w - 1) (by omega)
    simp only [h.zero, h.last, Int.add_zero] at e1 e2
    have hi0 : i ≠ 0 := by
      rintro rfl; rw [h'.zero, Int.add_zero] at e1; exact ne e1
    have c := h'.conf 0
    have p := h.pos
    have p' := h'.pos
    have hz : z < n := by
      have a := (h.conf 0).lt (show 0 < w - 1 by omega) (by omega)
      have := h.zero; have := h.last; simp only at a; omega
    have e3 : (t' i - z) % n = t' k % n := by
      have a1 : (A + ((n : Int) - z) - A) % n = (A' + t' k - (A' + t' i)) % n := by
        rw [Int.sub_emod, e2, e1, ← Int.sub_emod]
      have a2 : (t' i + (A + ((n : Int) - z) - A)) % n = (t' i + (A' + t' k - (A' + t' i))) % n := by
        rw [Int.add_emod, a1, ← Int.add_emod]
      rw [show t' i + (A + ((n : Int) - z) - A) = t' i - z + n by omega, Int.add_emod_self,
        show t' i + (A' + t' k - (A' + t' i)) = t' k by omega] at a2
      exact a2
    have b1 := c.le (Nat.zero_le k) hk
    have b2 := c.le (show k ≤ w - 1 by omega) (by omega)
    have b3 := c.le (Nat.zero_le i) hi
    have b4 := c.le (show i ≤ w - 1 by omega) (by omega)
    have b5 := c.le (Nat.zero_le (i - 1)) (by omega)
    have g := h'.gap (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at g
    have hz0 := h'.zero
    have hl := h'.last
    simp only at b1 b2 b3 b4 b5
    by_cases s : 0 ≤ t' i - z
    · have := eq_of_mod e3 (by omega) (by omega)
      have hki : k < i := Nat.lt_of_not_le fun h => by have := c.le h hk; simp only at this; omega
      have := c.le (show k ≤ i - 1 by omega) (by omega)
      simp only at this; omega
    · rw [← Int.add_emod_self (a := t' i - z)] at e3
      have := eq_of_mod e3 (by omega) (by omega)
      omega
  have hA : A % n = A' % n := by
    refine Classical.byContradiction fun ne => ?_
    have a := key h h' e ne
    have b := key h' h e.symm (fun k => ne k.symm)
    omega
  refine ⟨hA, ?_⟩
  -- the relative positions have the same members
  have mem : ∀ {t t' : Vec} {z z' A A' : Int}, Cham w n t z → Cham w n t' z' →
      word n w (fun i => A + t i) = word n w (fun i => A' + t' i) → A % n = A' % n →
      ∀ i, i < w → ∃ j, j < w ∧ t i = t' j := by
    intro t t' z z' A A' h h' e hA i hi
    obtain ⟨j, hj, e1⟩ := word_eq_iff hn e i hi
    have e2 : (A + t i - A) % n = (A' + t' j - A') % n := by
      rw [Int.sub_emod, e1, hA, ← Int.sub_emod]
    rw [show A + t i - A = t i by omega, show A' + t' j - A' = t' j by omega] at e2
    have a1 := (h.conf 0).le (Nat.zero_le i) hi
    have a2 := (h.conf 0).le (show i ≤ w - 1 by omega) (by omega)
    have a3 := (h'.conf 0).le (Nat.zero_le j) hj
    have a4 := (h'.conf 0).le (show j ≤ w - 1 by omega) (by omega)
    have := h.pos; have := h'.pos; have := h.last; have := h'.last; have := h.zero; have := h'.zero
    simp only at a1 a2 a3 a4
    exact ⟨j, hj, eq_of_mod e2 (by omega) (by omega)⟩
  have m1 := mem h h' e hA
  have m2 := mem h' h e.symm hA.symm
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    obtain ⟨j, hj, e1⟩ := m1 i hi
    obtain ⟨k, hk, e2⟩ := m2 i hi
    rcases Nat.lt_trichotomy j i with a | a | a
    · have := ih j a hj
      have := (h.conf 0).lt a hi
      simp only at this; omega
    · rw [e1, a]
    · rcases Nat.lt_trichotomy k i with b | b | b
      · have := ih k b hk
        have := (h'.conf 0).lt b hi
        simp only at this; omega
      · rw [e2, b]
      · have b1 := (h.conf 0).lt b hk
        have b2 := (h'.conf 0).lt a hj
        simp only at b1 b2; omega

/-- Rotating a word moves all tokens. -/
theorem word_rotate {n w : Nat} (P : Vec) (t : Nat) :
    (word n w P).rotateLeft t = word n w (fun i => P i - t) := by
  classical
  apply List.ext_getElem?
  intro c
  by_cases hn : n ≤ 1
  · have : (word n w P).rotateLeft t = word n w P := by
      unfold List.rotateLeft; rw [length_word, if_pos hn]
    rw [this]
    by_cases hc : c < n
    · have h1 : n = 1 := by omega
      subst h1
      exact congrArg (·[c]?) (word_congr fun i _ => by simp only [Int.ofNat_one, Int.emod_one])
    · rw [List.getElem?_eq_none (by rw [length_word]; omega),
        List.getElem?_eq_none (by rw [length_word]; omega)]
  · have hr : (word n w P).rotateLeft t = (word n w P).drop (t % n) ++ (word n w P).take (t % n) := by
      unfold List.rotateLeft; simp only [length_word]; rw [if_neg hn]
    have ht := Nat.mod_lt t (show 0 < n by omega)
    by_cases hc : c < n
    · have e : ((word n w P).rotateLeft t)[c]? = (word n w P)[(c + t) % n]? := by
        rw [hr, List.getElem?_append, List.length_drop, length_word]
        have e0 : (c + t) % n = (c + t % n) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
        rw [e0]
        generalize t % n = s at *
        by_cases a : c < n - s
        · rw [if_pos a, List.getElem?_drop, Nat.mod_eq_of_lt (show c + s < n by omega), Nat.add_comm]
        · rw [if_neg a, List.getElem?_take, if_pos (by omega),
            (Nat.mod_eq_sub_mod (show n ≤ c + s by omega)).trans
              (Nat.mod_eq_of_lt (show c + s - n < n by omega))]
          congr 1; omega
      rw [e, get_word (Nat.mod_lt _ (by omega)), get_word hc, Option.some.injEq, decide_eq_decide]
      have k : ∀ x : Int, x % n = ((c + t) % n : Nat) ↔ (x - t) % n = c := by
        intro x
        have hc' : (c : Int) = (c : Int) % n := (Int.emod_eq_of_lt (by omega) (by omega)).symm
        rw [Int.ofNat_emod, Int.natCast_add]
        constructor
        · intro h
          rw [hc', Int.sub_emod, h, ← Int.sub_emod]; congr 1; omega
        · intro h
          rw [hc'] at h
          have : (x - t + t) % n = (c + t) % n := by rw [Int.add_emod, h, ← Int.add_emod]
          rwa [Int.sub_add_cancel] at this
      simp only [k]
    · rw [List.getElem?_eq_none (by rw [hr, List.length_append, List.length_drop, List.length_take, length_word]; omega),
        List.getElem?_eq_none (by rw [length_word]; omega)]

end Flash
