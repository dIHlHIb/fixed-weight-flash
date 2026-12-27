import Flash.Connect
/-!
# Finite lists of vectors, and at least `n` tiles of high margin
-/
namespace Flash

/-- All vectors with entries `0, …, N-1` at the indices below `k` and 0 from `k` on. -/
def vecs (N : Nat) : Nat → List Vec
  | 0 => [fun _ => 0]
  | k + 1 => (List.range N).flatMap fun (v : Nat) =>
    (vecs N k).map fun (g : Vec) (i : Nat) => if i = k then (v : Int) else g i

theorem length_vecs (N k : Nat) : (vecs N k).length = N ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [vecs]
    rw [length_flatMap_const (k := N ^ k) (fun x _ => by rw [List.length_map, ih]),
      List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_vecs {N : Nat} : ∀ {k : Nat} {b : Vec}, (∀ i, i < k → 0 ≤ b i ∧ b i < N) →
    (∀ i, k ≤ i → b i = 0) → b ∈ vecs N k := by
  intro k
  induction k with
  | zero =>
    intro b _ h
    have : b = fun _ => 0 := funext fun i => h i (by omega)
    simp [vecs, this]
  | succ k ih =>
    intro b h h'
    simp only [vecs, List.mem_flatMap, List.mem_map, List.mem_range]
    have hk := h k (by omega)
    refine ⟨(b k).toNat, by omega, fun i => if i = k then 0 else b i, ih ?_ ?_, ?_⟩
    · intro i hi; simp only [if_neg (show i ≠ k by omega)]; exact h i (by omega)
    · intro i hi
      by_cases e : i = k
      · simp only [e, if_true]
      · simp only [if_neg e]; exact h' i (by omega)
    · funext i
      by_cases e : i = k
      · simp only [e, if_true]; omega
      · simp only [if_neg e]

/-- Entries of a vector in the region lie between 0 and `n + 3`. -/
theorem gap_bounds {r n : Nat} (hr : 2 ≤ r) {b : Vec} {m : Int} (hm : 0 ≤ m) (h : Gap r n b m) :
    ∀ i, i < r → m ≤ b i ∧ b i + 2 * m ≤ n + 3 := by
  have h1 : ∀ i, i < r → m ≤ b i := by
    intro i
    induction i with
    | zero => exact fun _ => h.1
    | succ i ih => intro hi; have := ih (by omega); have := h.2.1 i hi; omega
  have h2 : ∀ k i, i + k + 1 = r → b i + 2 * m ≤ n + 3 := by
    intro k
    induction k with
    | zero => intro i hi; have := h.2.2; rwa [show r - 1 = i by omega] at this
    | succ k ih => intro i hi; have := ih (i + 1) (by omega); have := h.2.1 i (by omega); omega
  exact fun i hi => ⟨h1 i hi, h2 (r - 1 - i) i (by omega)⟩

theorem reg_mem_vecs {r n : Nat} (hr : 2 ≤ r) {m : Int} (hm : 0 ≤ m) {b : Vec} (h : Reg r n m b) :
    b ∈ vecs (n + 4) r := by
  refine mem_vecs (fun i hi => ?_) h.1.1
  have := gap_bounds hr hm h.2 i hi
  omega

/-- Division with remainder is unique. -/
theorem euclid_unique {w a b d e : Int} (h : w * a + d = w * b + e) (hd : 0 ≤ d) (hd' : d < w)
    (he : 0 ≤ e) (he' : e < w) : a = b ∧ d = e := by
  have h1 : (w * a + d) / w = a := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hd hd']; omega
  have h2 : (w * b + e) / w = b := by
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt he he']; omega
  rw [h] at h1
  have : a = b := h1.symm.trans h2
  subst this
  exact ⟨rfl, by omega⟩

/-- A family of tiles with margin `m`: first entry `m + w u`, second gap `m + w v`, the other gaps
`m`, and the last entry corrected to make the sum a multiple of `w`. -/
def famRaw (r : Nat) (m u v : Int) : Vec := fun i =>
  if i < r then m + (r + 2) * u + (if i = 0 then 0 else i * m + (r + 2) * v) else 0

def fam (r : Nat) (m u v : Int) : Vec := fun i =>
  famRaw r m u v i + if i = r - 1 then (- sum r (famRaw r m u v)) % ((r : Int) + 2) else 0

theorem fam_reg {r n : Nat} (hr : 2 ≤ r) {m u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ((r : Int) + 2) * m + (r + 2) * u + (r + 2) * v + (r + 2) ≤ n + 3) :
    Reg r n m (fam r m u v) := by
  have m0 := Int.emod_nonneg (- sum r (famRaw r m u v)) (show ((r : Int) + 2) ≠ 0 by omega)
  have m1 := Int.emod_lt_of_pos (- sum r (famRaw r m u v)) (show 0 < ((r : Int) + 2) by omega)
  have u0 : 0 ≤ ((r : Int) + 2) * u := Int.mul_nonneg (by omega) hu
  have v0 : 0 ≤ ((r : Int) + 2) * v := Int.mul_nonneg (by omega) hv
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · simp only [fam, famRaw]; rw [if_neg (by omega), if_neg (by omega)]; rfl
  · unfold fam
    generalize he : (- sum r (famRaw r m u v)) % ((r : Int) + 2) = e
    have h1 : sum r (fun i => famRaw r m u v i + if i = r - 1 then e else 0) =
        sum r (famRaw r m u v) + e := by
      rw [sum_add]
      congr 1
      have : ∀ k, sum k (fun i => if i = r - 1 then e else 0) = if r - 1 < k then e else 0 := by
        intro k
        induction k with
        | zero => simp [sum]
        | succ k ih => simp only [sum, ih]; split <;> split <;> split <;> omega
      rw [this, if_pos (by omega)]
    rw [h1, ← he, Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_right_neg]; rfl
  · simp only [fam, famRaw]
    rw [if_pos (by omega), if_neg (show ¬ 0 = r - 1 by omega), if_pos trivial]; omega
  · simp only [fam, famRaw]
    rw [if_pos hi, if_pos (show i < r by omega), if_neg (show ¬ i + 1 = 0 by omega),
      if_neg (show ¬ i = r - 1 by omega)]
    rw [show ((i + 1 : Nat) : Int) * m = i * m + m by rw [Int.natCast_add, Int.add_mul]; simp]
    split
    · next e => subst e; split <;> simp <;> omega
    · split <;> omega
  · simp only [fam, famRaw]
    rw [if_pos (show r - 1 < r by omega), if_neg (show ¬ r - 1 = 0 by omega), if_pos trivial]
    rw [show ((r - 1 : Nat) : Int) * m = r * m - m by
      rw [Int.ofNat_sub (by omega), Int.sub_mul]; simp]
    rw [Int.add_mul (r : Int) 2 m] at h
    omega

theorem fam_inj {r : Nat} (hr : 2 ≤ r) {m u v u' v' : Int} (h : fam r m u v = fam r m u' v') :
    u = u' ∧ v = v' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [fam, famRaw] at h0 h1
  rw [if_pos (show 0 < r by omega), if_pos (show 0 < r by omega), if_neg (show ¬ 0 = r - 1 by omega),
    if_neg (show ¬ 0 = r - 1 by omega)] at h0
  rw [if_pos (show 1 < r by omega), if_pos (show 1 < r by omega)] at h1
  have e1 := euclid_unique (w := (r : Int) + 2) (a := u) (b := u') (d := 0) (e := 0)
    (by simp only [if_true] at h0; omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨e1.1, ?_⟩
  rw [e1.1] at h1
  have m0 := fun u v => Int.emod_nonneg (- sum r (famRaw r m u v)) (show ((r : Int) + 2) ≠ 0 by omega)
  have m1 := fun u v => Int.emod_lt_of_pos (- sum r (famRaw r m u v)) (show 0 < ((r : Int) + 2) by omega)
  simp only [Nat.one_ne_zero, if_false] at h1
  have a0 := m0 u' v; have a1 := m1 u' v; have b0 := m0 u' v'; have b1 := m1 u' v'
  generalize (- sum r (famRaw r m u' v)) % ((r : Int) + 2) = x at *
  generalize (- sum r (famRaw r m u' v')) % ((r : Int) + 2) = y at *
  refine (euclid_unique (w := (r : Int) + 2) (a := v) (b := v') (d := if 1 = r - 1 then x else 0)
    (e := if 1 = r - 1 then y else 0) (by omega) ?_ ?_ ?_ ?_).1 <;> split <;> omega

/-- There are at least `n` tiles with margin `m` once `n ≥ 2 (w m + 2 w² + w)`, with `w = r + 2`. -/
theorem many_tiles {r n : Nat} (hr : 2 ≤ r) (m : Nat)
    (hn : 2 * ((r + 2) * m + 2 * ((r + 2) * (r + 2)) + (r + 2)) ≤ n) :
    ∃ L : List Vec, L.Nodup ∧ L.length = n ∧ ∀ b ∈ L, Reg r n m b := by
  let g : Nat → Vec := fun k => fam r m ((k % (2 * (r + 2)) : Nat)) ((k / (2 * (r + 2)) : Nat))
  refine ⟨(List.range n).map g, nodup_map (nodup_range n) ?_, by simp, ?_⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := fam_inj hr h
    rw [← Nat.div_add_mod x (2 * (r + 2)), ← Nat.div_add_mod y (2 * (r + 2))]
    rw [Int.ofNat.inj h1, Int.ofNat.inj h2]
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hk
    refine fam_reg hr (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) ?_
    have h1 := Nat.div_add_mod k (2 * (r + 2))
    have h2 := Nat.mod_lt k (show 0 < 2 * (r + 2) by omega)
    generalize k % (2 * (r + 2)) = u at *
    generalize k / (2 * (r + 2)) = v at *
    have h3 : (r + 2) * (u + 1) ≤ (r + 2) * (2 * (r + 2)) := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_add, Nat.mul_left_comm] at h3
    rw [Nat.mul_assoc] at h1
    have h4 : (r + 2) * m + (r + 2) * u + (r + 2) * v + (r + 2) ≤ n + 3 := by omega
    exact_mod_cast h4

end Flash
