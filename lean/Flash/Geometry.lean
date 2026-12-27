import Flash.Adjust
/-!
# The tiles as sets of points: positions of the tokens at a node

A tile is an integer vector `b` (a function, zero from index `r` on) with sum divisible by `r + 2`.
The word at a node has `r + 2` tokens: the anchor at 0, then `site p 0 < … < site p (r-1)`, and
the last token at `n - z`, where `z` is the depth.
-/
namespace Flash

abbrev Vec := Nat → Int

/-- Sum of the first `r` entries. -/
def sum : Nat → Vec → Int
  | 0, _ => 0
  | k + 1, b => sum k b + b k

theorem sum_add (r : Nat) (b c : Vec) : sum r (fun i => b i + c i) = sum r b + sum r c := by
  induction r with
  | zero => simp [sum]
  | succ r ih => simp only [sum, ih]; omega

theorem sum_congr {r : Nat} {b c : Vec} (h : ∀ i, i < r → b i = c i) : sum r b = sum r c := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sum]; rw [ih fun i hi => h i (by omega), h r (by omega)]

theorem sum_zero (r : Nat) : sum r (fun _ => 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sum, ih]

theorem sum_one (r : Nat) : sum r (fun _ => 1) = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sum, ih]; omega

theorem sum_single {r j : Nat} (hj : j < r) : sum r (fun i => if i = j then 1 else 0) = 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [sum]
    by_cases h : j = r
    · subst h
      rw [sum_congr (c := fun _ => 0) (fun i hi => by simp; omega), sum_zero]; simp
    · rw [ih (by omega), if_neg (by omega)]; rfl

/-- The lattice step in direction `j`: all ones, one more in entry 0, one more in entry `j`. -/
def eps (r j : Nat) : Vec := fun i =>
  if i < r then 1 + (if i = 0 then 1 else 0) + (if i = j then 1 else 0) else 0

def up (r : Nat) (b : Vec) (j : Nat) : Vec := fun i => b i + eps r j i
def dn (r : Nat) (b : Vec) (j : Nat) : Vec := fun i => b i - eps r j i

theorem up_dn (r : Nat) (b : Vec) (j : Nat) : up r (dn r b j) j = b := by
  funext i; simp only [up, dn]; omega
theorem dn_up (r : Nat) (b : Vec) (j : Nat) : dn r (up r b j) j = b := by
  funext i; simp only [up, dn]; omega

theorem sum_eps {r j : Nat} (hj : j < r) : sum r (eps r j) = r + 2 := by
  have : sum r (eps r j) =
      sum r (fun i => ((fun i => 1 + (if i = 0 then 1 else 0)) i : Int) + if i = j then 1 else 0) :=
    sum_congr fun i hi => by simp only [eps, if_pos hi]
  rw [this, sum_add, sum_single hj, sum_add, sum_one, sum_single (by omega)]
  omega

/-- The coordinate advanced first on the level at depth `z`. -/
def ord (r z : Nat) : Nat := if z % 3 = 0 ∧ 3 ≤ z ∧ z / 3 - 1 < r then z / 3 - 1 else 1

theorem ord_lt {r z : Nat} (hr : 2 ≤ r) : ord r z < r := by
  unfold ord; split <;> omega

/-- The place of coordinate `i` in the cyclic order that starts with `q`. -/
def place (r q i : Nat) : Nat := if q ≤ i then i - q else i + r - q

theorem place_lt_one {r q i : Nat} (hq : q < r) (_ : i < r) : place r q i < 1 ↔ i = q := by
  unfold place; split <;> omega

/-- Offset of label `l ≤ r`: the first `l` coordinates in the order of the level are advanced. -/
def off (r z l : Nat) : Vec := fun i => if i < r ∧ place r (ord r z) i < l then 1 else 0

/-- The coordinate advanced in the step from label `l` to `l + 1`. -/
def nextC (r z l : Nat) : Nat := if ord r z + l < r then ord r z + l else ord r z + l - r

theorem nextC_lt {r z l : Nat} (hr : 2 ≤ r) (hl : l < r) : nextC r z l < r := by
  have := ord_lt (z := z) hr
  unfold nextC; split <;> omega

theorem off_succ {r z l : Nat} (hr : 2 ≤ r) (hl : l < r) (i : Nat) :
    off r z (l + 1) i = off r z l i + if i = nextC r z l then 1 else 0 := by
  have h := ord_lt (z := z) hr
  unfold off nextC place
  generalize ord r z = q at *
  by_cases h1 : i < r <;> by_cases h2 : q ≤ i <;> by_cases h3 : q + l < r <;>
    simp only [h1, h2, h3, if_true, if_false, true_and, false_and] <;> (repeat' split) <;> omega

theorem off_zero (r z i : Nat) : off r z 0 i = 0 := by simp [off]

theorem off_full {r z i : Nat} (hr : 2 ≤ r) (hi : i < r) : off r z r i = 1 := by
  have h := ord_lt (z := z) hr
  unfold off place
  rw [if_pos]
  refine ⟨hi, ?_⟩
  split <;> omega

theorem off_01 (r z l i : Nat) : 0 ≤ off r z l i ∧ off r z l i ≤ 1 := by
  unfold off; split <;> omega

theorem off_ge {r z l i : Nat} (h : r ≤ i) : off r z l i = 0 := by
  unfold off; rw [if_neg (by omega)]

theorem sum_off {r z : Nat} (hr : 2 ≤ r) : ∀ l, l ≤ r → sum r (off r z l) = l := by
  intro l
  induction l with
  | zero => intro _; rw [sum_congr (c := fun _ => 0) (fun i _ => off_zero r z i), sum_zero]; rfl
  | succ l ih =>
    intro hl
    rw [sum_congr (c := fun i => off r z l i + if i = nextC r z l then 1 else 0)
      (fun i _ => off_succ hr (by omega) i), sum_add, ih (by omega),
      sum_single (nextC_lt hr (by omega))]
    omega

/-- Positions of the middle tokens at a node. -/
def site (r : Nat) (p : Node Vec) : Vec := fun i =>
  if p.l = r + 1 then p.t i - (if i = 0 then 1 else 0) else p.t i + off r p.z p.l i

/-- Positions of all tokens at a node, relative to the anchor. -/
def tok (r n : Nat) (p : Node Vec) : Vec := fun i =>
  if i = 0 then 0 else if i ≤ r then site r p (i - 1) else (n : Int) - p.z

/-- A tile: entries from `r` on are zero and the sum is a multiple of `r + 2`. -/
def IsTile (r : Nat) (b : Vec) : Prop := (∀ i, r ≤ i → b i = 0) ∧ sum r b % ((r : Int) + 2) = 0

theorem isTile_up {r j : Nat} {b : Vec} (hj : j < r) (h : IsTile r b) : IsTile r (up r b j) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [up, eps, h.1 i hi, if_neg (Nat.not_lt.2 hi)]; rfl
  · have : sum r (up r b j) = sum r b + (r + 2) := by
      unfold up; rw [sum_add, sum_eps hj]
    rw [this, Int.add_emod_self]; exact h.2

theorem isTile_dn {r j : Nat} {b : Vec} (hj : j < r) (h : IsTile r b) : IsTile r (dn r b j) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [dn, eps, h.1 i hi, if_neg (Nat.not_lt.2 hi)]; rfl
  · have : sum r b = sum r (dn r b j) + (r + 2) := by
      rw [← sum_eps hj, ← sum_add]
      exact sum_congr fun i _ => by simp only [dn]; omega
    have h2 := h.2
    rw [this, Int.add_emod_self] at h2; exact h2

theorem sum_site {r : Nat} (hr : 2 ≤ r) (p : Node Vec) (hl : p.l ≤ r + 1) :
    sum r (site r p) = if p.l = r + 1 then sum r p.t - 1 else sum r p.t + p.l := by
  by_cases h : p.l = r + 1
  · rw [if_pos h]
    have : sum r p.t = sum r (site r p) + 1 := by
      rw [← sum_single (show 0 < r by omega), ← sum_add]
      exact sum_congr fun i _ => by simp only [site, if_pos h]; omega
    omega
  · rw [if_neg h, ← sum_off (z := p.z) hr p.l (by omega), ← sum_add]
    exact sum_congr fun i _ => by simp only [site, if_neg h]

/-- **The tiles cover every level without overlap**: a node is determined by its depth and
its positions. -/
theorem site_inj {r : Nat} (hr : 2 ≤ r) {p q : Node Vec} (hp : IsTile r p.t) (hq : IsTile r q.t)
    (lp : p.l ≤ r + 1) (lq : q.l ≤ r + 1) (hz : p.z = q.z)
    (h : ∀ i, i < r → site r p i = site r q i) : p = q := by
  have hs := sum_congr h
  rw [sum_site hr p lp, sum_site hr q lq] at hs
  have h1 := Int.emod_add_ediv (sum r p.t) (r + 2)
  have h2 := Int.emod_add_ediv (sum r q.t) (r + 2)
  rw [hp.2] at h1
  rw [hq.2] at h2
  generalize sum r p.t / ((r : Int) + 2) = a at *
  generalize sum r q.t / ((r : Int) + 2) = b at *
  have key : ∀ a b : Int, ∀ d : Int, ((r : Int) + 2) * a + d = ((r : Int) + 2) * b →
      -((r : Int) + 2) < d → d < (r : Int) + 2 → d = 0 := by
    intro a b d e d1 d2
    have e1 : ((r : Int) + 2) * (b - a) = d := by rw [Int.mul_sub]; omega
    have e2 : b - a = 0 := by
      rcases Int.lt_trichotomy (b - a) 0 with h | h | h
      · have := Int.mul_le_mul_of_nonneg_left (show b - a ≤ -1 by omega)
          (show (0 : Int) ≤ (r : Int) + 2 by omega)
        omega
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b - a by omega)
          (show (0 : Int) ≤ (r : Int) + 2 by omega)
        omega
    rw [e2] at e1; omega
  have hl : p.l = q.l := by
    split at hs <;> split at hs
    · omega
    · have := key b a (q.l + 1) (by omega) (by omega) (by omega); omega
    · have := key a b (p.l + 1) (by omega) (by omega) (by omega); omega
    · have := key b a ((q.l : Int) - p.l) (by omega) (by omega) (by omega); omega
  refine Node.ext' ?_ hl hz
  funext i
  by_cases hi : i < r
  · have := h i hi
    unfold site at this
    rw [hl, hz] at this
    split at this <;> omega
  · rw [hp.1 i (by omega), hq.1 i (by omega)]

/-- Every vector is the position of a node at every depth. -/
theorem exists_site {r : Nat} (hr : 2 ≤ r) (y : Vec) (z : Nat) :
    ∃ p : Node Vec, p.z = z ∧ p.l ≤ r + 1 ∧ IsTile r p.t ∧ ∀ i, i < r → site r p i = y i := by
  have m0 := Int.emod_nonneg (sum r y) (show ((r : Int) + 2) ≠ 0 by omega)
  have m1 := Int.emod_lt_of_pos (sum r y) (show 0 < ((r : Int) + 2) by omega)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le m0
  have hd := Int.emod_add_ediv (sum r y) (r + 2)
  by_cases h : m = r + 1
  · refine ⟨⟨fun i => if i < r then y i + (if i = 0 then 1 else 0) else 0, r + 1, z⟩, rfl,
      Nat.le_refl _, ⟨fun i hi => if_neg (by omega), ?_⟩, ?_⟩
    · have : sum r (fun i => if i < r then y i + (if i = 0 then 1 else 0) else 0) = sum r y + 1 := by
        refine Eq.trans ?_ (congrArg (sum r y + ·) (sum_single (show 0 < r by omega)))
        simp only
        rw [← sum_add]
        exact sum_congr fun i hi => if_pos hi
      simp only [this]
      have : sum r y + 1 = ((r : Int) + 2) * (sum r y / ((r : Int) + 2) + 1) := by
        rw [Int.mul_add]; omega
      rw [this, Int.mul_emod_right]
    · intro i hi
      simp only [site, if_true, if_pos hi]; omega
  · refine ⟨⟨fun i => if i < r then y i - off r z m i else 0, m, z⟩, rfl,
      by simp only; omega, ⟨fun i hi => if_neg (by omega), ?_⟩, ?_⟩
    · have : sum r y = sum r (fun i => if i < r then y i - off r z m i else 0) + m := by
        rw [← sum_off (z := z) hr m (by omega), ← sum_add]
        exact sum_congr fun i hi => by simp only [if_pos hi]; omega
      simp only
      have : sum r (fun i => if i < r then y i - off r z m i else 0) =
          ((r : Int) + 2) * (sum r y / ((r : Int) + 2)) := by omega
      rw [this, Int.mul_emod_right]
    · intro i hi
      simp only [site, if_neg h, if_pos hi]; omega

/-- All gaps of the vector are at least `m`; the last one, up to `n + 3`, is at least `2 m`. -/
def Gap (r n : Nat) (b : Vec) (m : Int) : Prop :=
  m ≤ b 0 ∧ (∀ i, i + 1 < r → b i + m ≤ b (i + 1)) ∧ b (r - 1) + 2 * m ≤ n + 3

theorem Gap.mono {r n : Nat} {b : Vec} {m k : Int} (h : Gap r n b m) (hk : k ≤ m) : Gap r n b k :=
  ⟨by have := h.1; omega, fun i hi => by have := h.2.1 i hi; omega, by have := h.2.2; omega⟩

/-- Token positions relative to the anchor, whose backward gap `z` is the strict minimum of the
circular gaps. -/
structure Cham (w n : Nat) (t : Vec) (z : Int) : Prop where
  pos : 1 ≤ z
  zero : t 0 = 0
  last : t (w - 1) = n - z
  gap : ∀ i, i + 1 < w → t i + z < t (i + 1)

/-- The word at every used node has the anchor as its unique token with least backward gap. -/
theorem cham_tok {r n : Nat} (hr : 2 ≤ r) {E : Vec → Nat → Prop} {Z : Vec → Nat} {T : Vec → Prop}
    (hT : ∀ t, T t → Gap r n t (Z t + 3)) {p : Node Vec} (hp : Used r E Z T p) :
    Cham (r + 2) n (tok r n p) p.z := by
  obtain ⟨h0, h1, h2⟩ := hp
  obtain ⟨g0, g1, g2⟩ := hT _ h0
  have bd : ∀ i, site r p i ≤ p.t i + 1 ∧ (p.l = r + 1 → site r p i ≤ p.t i) ∧
      p.t i - 1 ≤ site r p i ∧ (p.l ≠ r + 1 → p.t i ≤ site r p i) ∧ (i ≠ 0 → p.t i ≤ site r p i) := by
    intro i
    have := off_01 r p.z p.l i
    unfold site
    by_cases hl : p.l = r + 1
    · rw [if_pos hl]
      by_cases hi : i = 0
      · rw [if_pos hi]; omega
      · rw [if_neg hi]; omega
    · rw [if_neg hl]; omega
  refine ⟨by omega, by simp [tok], ?_, ?_⟩
  · simp only [tok]; rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi
    simp only [tok]
    rw [if_neg (show i + 1 ≠ 0 by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl, if_pos (by omega)]
      have := bd 0
      simp only [Nat.add_sub_cancel, Nat.zero_add, Nat.sub_self] at *
      omega
    · rw [if_neg hi0]
      by_cases hir : i = r
      · subst hir
        rw [if_pos (Nat.le_refl _), if_neg (by omega)]
        have := bd (i - 1)
        omega
      · rw [if_pos (by omega), if_pos (by omega)]
        have a := bd (i - 1)
        have b := bd (i + 1 - 1)
        have c := g1 (i - 1) (by omega)
        rw [show i - 1 + 1 = i + 1 - 1 from by omega] at c
        omega

/-- 1 if the step out of `p` moves the anchor, else 0. -/
noncomputable def shift (r : Nat) (E : Vec → Nat → Prop) (Z : Vec → Nat) (p : Node Vec) : Int :=
  if (nxt r (up r) (dn r) E Z p).z = p.z + 1 then 1 else 0

/-- **Every step of the successor function moves exactly one token one cell forward.** -/
theorem step_tok {r n : Nat} (hr : 2 ≤ r) {E : Vec → Nat → Prop} {Z : Vec → Nat} {T : Vec → Prop}
    (hE : ∀ t j, E t j → j < r) (hZ : ∀ t, T t → 3 * r + 2 ≤ Z t) {p : Node Vec}
    (hp : Used r E Z T p) :
    ∃ i₀, i₀ < r + 2 ∧ ∀ i, i < r + 2 →
      shift r E Z p + tok r n (nxt r (up r) (dn r) E Z p) i = tok r n p i + if i = i₀ then 1 else 0 := by
  obtain ⟨t, l, z⟩ := p
  obtain ⟨h0, h1, h2⟩ := hp
  have hZ' := hZ _ h0
  simp only at h0 h1 h2 hZ'
  -- a coordinate step
  have coord : ∀ p q : Node Vec, ∀ k, k < r → nxt r (up r) (dn r) E Z p = q → q.z = p.z →
      (∀ i, i < r → site r q i = site r p i + if i = k then 1 else 0) →
      ∃ i₀, i₀ < r + 2 ∧ ∀ i, i < r + 2 →
      shift r E Z p + tok r n (nxt r (up r) (dn r) E Z p) i = tok r n p i + if i = i₀ then 1 else 0 := by
    intro p q k hk e ez hs
    refine ⟨k + 1, by omega, fun i hi => ?_⟩
    unfold shift
    rw [e, if_neg (by omega)]
    simp only [tok]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_neg (by omega)]
    · rw [if_neg hi0, if_neg hi0]
      by_cases hir : i ≤ r
      · rw [if_pos hir, if_pos hir, hs _ (by omega)]
        by_cases hik : i = k + 1
        · rw [if_pos hik, if_pos (by omega)]; omega
        · rw [if_neg hik, if_neg (by omega)]; omega
      · rw [if_neg hir, if_neg hir, if_neg (by omega), ez]; omega
  -- an anchor step
  have diag : ∀ p q : Node Vec, nxt r (up r) (dn r) E Z p = q → q.z = p.z + 1 →
      (∀ i, i < r → site r q i + 1 = site r p i) →
      ∃ i₀, i₀ < r + 2 ∧ ∀ i, i < r + 2 →
      shift r E Z p + tok r n (nxt r (up r) (dn r) E Z p) i = tok r n p i + if i = i₀ then 1 else 0 := by
    intro p q e ez hs
    refine ⟨0, by omega, fun i hi => ?_⟩
    unfold shift
    rw [e, if_pos ez]
    simp only [tok]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_pos hi0]; omega
    · rw [if_neg hi0, if_neg hi0, if_neg hi0]
      by_cases hir : i ≤ r
      · rw [if_pos hir, if_pos hir]
        have := hs (i - 1) (by omega); omega
      · rw [if_neg hir, if_neg hir, ez]; omega
  by_cases hl : l = r + 1
  · subst hl
    by_cases hz1 : z = 1
    · subst hz1
      refine coord _ ⟨t, 0, 1⟩ 0 (by omega) (by simp [nxt]) rfl fun i hi => ?_
      simp only [site, if_true, off_zero]
      rw [if_neg (by omega)]
      split <;> omega
    · by_cases he : E (dn r t (z / 3)) (z / 3) ∧ z % 3 = 2
      · have hj := hE _ _ he.1
        refine diag _ ⟨dn r t (z / 3), 1, z + 1⟩ (by simp only [nxt]; rw [if_pos trivial, if_neg hz1, if_pos he])
          rfl fun i hi => ?_
        have o : ord r (z + 1) = z / 3 := by
          unfold ord; rw [if_pos (by omega)]; omega
        simp only [site, if_true, dn, eps, if_pos hi, off, o, place_lt_one hj hi, hi, true_and]
        rw [if_neg (by omega)]
        omega
      · refine ⟨r + 1, by omega, fun i hi => ?_⟩
        have e : nxt r (up r) (dn r) E Z ⟨t, r + 1, z⟩ = ⟨t, r + 1, z - 1⟩ := by
          simp only [nxt]; rw [if_pos trivial, if_neg hz1, if_neg he]
        unfold shift
        rw [e, if_neg (by simp only; omega)]
        simp only [tok, site, if_true]
        by_cases hi0 : i = 0
        · rw [if_pos hi0, if_pos hi0, if_neg (by omega)]
        · rw [if_neg hi0, if_neg hi0]
          by_cases hir : i ≤ r
          · rw [if_pos hir, if_pos hir, if_neg (show ¬ i = r + 1 by omega)]; omega
          · rw [if_neg hir, if_neg hir, if_pos (by omega)]; omega
  · by_cases hlr : l = r
    · subst hlr
      by_cases he : E t (z / 3) ∧ z % 3 = 1
      · have hj := hE _ _ he.1
        refine coord _ ⟨up l t (z / 3), l + 1, z⟩ (z / 3) hj
          (by simp only [nxt]; rw [if_neg hl, if_pos trivial, if_pos he]) rfl fun i hi => ?_
        simp only [site, if_true, if_neg hl, off_full hr hi, up, eps, if_pos hi]
        omega
      · refine diag _ ⟨t, 0, z + 1⟩ (by simp only [nxt]; rw [if_neg hl, if_pos trivial, if_neg he])
          rfl fun i hi => ?_
        simp only [site, if_neg hl, off_full hr hi, off_zero]
        rw [if_neg (by omega)]; omega
    · by_cases hb : l = r - 1 ∧ z = Z t
      · refine diag _ ⟨t, r + 1, z + 1⟩
          (by simp only [nxt]; rw [if_neg hl, if_neg hlr, if_pos hb]) rfl fun i hi => ?_
        have o : ord r z = 1 := by unfold ord; rw [if_neg (by omega)]
        simp only [site, if_true, if_neg hl, off, o, place, hi, true_and]
        rw [hb.1]
        by_cases a : i = 0 <;> by_cases b : 1 ≤ i <;> simp only [a, b, if_true, if_false] <;>
          (try split) <;> omega
      · have e : nxt r (up r) (dn r) E Z ⟨t, l, z⟩ = ⟨t, l + 1, z⟩ := by
          simp only [nxt]; rw [if_neg hl, if_neg hlr, if_neg hb]
        refine coord _ _ (nextC r z l) (nextC_lt hr (by omega)) e rfl fun i hi => ?_
        simp only [site, if_neg hl, off_succ hr (show l < r by omega)]
        rw [if_neg (by omega)]; omega

end Flash
