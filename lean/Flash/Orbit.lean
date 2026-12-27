import Flash.Lift
/-!
# From the cycle of nodes to the cyclic code
-/
namespace Flash

/-- Iterates of a function. -/
def it {α : Type} (f : α → α) : Nat → α → α
  | 0, p => p
  | k + 1, p => f (it f k p)

theorem it_succ {α : Type} (f : α → α) (k : Nat) (p : α) : it f (k + 1) p = it f k (f p) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem Path.get {α : Type} {f : α → α} {p b : α} {l : List α} (h : Path f p l b) :
    (∀ k, k < l.length → l[k]? = some (it f k p)) ∧ it f l.length p = f b := by
  induction h with
  | one a =>
    refine ⟨fun k hk => ?_, rfl⟩
    have : k = 0 := by simpa using hk
    subst this; rfl
  | @cons a l b _ ih =>
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero => rfl
      | succ k =>
        rw [List.getElem?_cons_succ, it_succ]
        exact ih.1 k (by simpa using hk)
    · rw [List.length_cons, it_succ]; exact ih.2

theorem tok_succ {r : Nat} (n : Nat) (p : Node Vec) {i : Nat} (hi : i < r) :
    tok r n p (i + 1) = site r p i := by
  unfold tok; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

/-- Position of the anchor after `k` steps. -/
noncomputable def anc (r : Nat) (E : Vec → Nat → Prop) (Z : Vec → Nat) (p : Node Vec) : Nat → Int
  | 0 => 0
  | k + 1 => anc r E Z p k + shift r E Z (it (nxt r (up r) (dn r) E Z) k p)

theorem orbit {r n : Nat} (hr : 2 ≤ r) (hn : 2 ≤ n) {E : Vec → Nat → Prop} {Z : Vec → Nat}
    {T : Vec → Prop} (hE : ∀ t j, E t j → j < r) (hZ : ∀ t, T t → 3 * r + 2 ≤ Z t)
    (hT : ∀ t, T t → Gap r n t (Z t + 3)) (hI : ∀ t, T t → IsTile r t) {a : Node Vec}
    (h : Seg (nxt r (up r) (dn r) E Z) (nxt r (up r) (dn r) E Z a) a (Used r E Z T)) :
    ∃ s : Nat, 0 < s ∧
      (∀ l : List (Node Vec), l.Nodup → (∀ x, x ∈ l ↔ Used r E Z T x) → l.length = (r + 2) * s) ∧
      (s % n = 1 % n → ∃ G src, IsCode n (r + 2) G src ∧
        ∀ x, x ∈ G ↔ ∃ p, Used r E Z T p ∧ ∃ B : Int, x = word n (r + 2) (fun i => B + tok r n p i)) := by
  obtain ⟨l, path, nd, ml⟩ := h
  let f := nxt r (up r) (dn r) E Z
  let p₀ := f a
  let L := l.length
  obtain ⟨g1, g2⟩ := path.get
  have hL : 0 < L := List.length_pos_of_mem path.end_mem
  let q : Nat → Node Vec := fun k => it f k p₀
  have qL : ∀ k, q (k + L) = q k := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add]; exact g2
    | succ k ih => rw [show k + 1 + L = k + L + 1 by omega]; exact congrArg f ih
  have qU : ∀ k, Used r E Z T (q k) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      by_cases hk : k < L
      · exact (ml _).1 (List.mem_of_getElem? (g1 k hk))
      · have := qL (k - L)
        rw [show k - L + L = k by omega] at this
        rw [this]; exact ih _ (by omega)
  have qS : ∀ x, Used r E Z T x ↔ ∃ k, k < L ∧ x = q k := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 ((ml x).2 hx)
      refine ⟨k, hk, ?_⟩
      have := g1 k hk
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at this
      rw [← e, this]
    · rintro ⟨k, _, rfl⟩; exact qU k
  have qI : ∀ k k', k < L → k' < L → q k = q k' → k = k' := by
    intro k k' hk hk' e
    have a1 := g1 k hk
    have a2 := g1 k' hk'
    exact List.getElem?_inj hk nd (a1.trans ((congrArg some e).trans a2.symm))
  let A := anc r E Z p₀
  have st := fun k => step_tok (n := n) hr hE hZ (qU k)
  have AL : ∀ k, A (k + L) = A k + A L := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add]; show _ = (0 : Int) + _; omega
    | succ k ih =>
      have e1 : A (k + 1 + L) = A (k + L) + shift r E Z (q (k + L)) := by
        rw [show k + 1 + L = k + L + 1 by omega]; rfl
      have e2 : A (k + 1) = A k + shift r E Z (q k) := rfl
      rw [e1, e2, qL, ih]; omega
  have pot : ∀ k, sum (r + 2) (tok r n (q k)) + ((r + 2 : Nat) : Int) * A k =
      k + sum (r + 2) (tok r n p₀) := by
    intro k
    induction k with
    | zero => show _ + _ * (0 : Int) = _; rw [Int.mul_zero]; show sum _ (tok r n p₀) + 0 = _; omega
    | succ k ih =>
      obtain ⟨i₀, hi₀, hs⟩ := st k
      have e2 : A (k + 1) = A k + shift r E Z (q k) := rfl
      have e3 := sum_congr hs
      rw [sum_add (r + 2) (fun _ => shift r E Z (q k)), sum_const, sum_add, sum_single hi₀] at e3
      rw [e2, Int.mul_add]
      have e4 : q (k + 1) = nxt r (up r) (dn r) E Z (q k) := rfl
      rw [e4]; omega
  have hs : ((r + 2 : Nat) : Int) * A L = L := by
    have h1 := pot L
    have h2 : q L = p₀ := g2
    rw [h2] at h1; omega
  have hpos : 0 < A L := by
    refine Int.lt_of_mul_lt_mul_left (a := ((r + 2 : Nat) : Int)) ?_ (by omega)
    rw [Int.mul_zero, hs]; omega
  obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hpos)
  rw [es] at hs hpos
  have hs' : (r + 2) * s = L := by exact_mod_cast hs
  refine ⟨s, by omega, fun l' n' m' => ?_, fun hmod => ?_⟩
  · rw [hs']; exact nodup_length_eq n' nd fun x => (m' x).trans (ml x).symm
  · obtain ⟨G, src, c1, _, c3⟩ := lift (n := n) (w := r + 2) (L := L) (t := fun k => tok r n (q k))
      (A := A) (z := fun k => (q k).z) (s := s) (by omega) hn hL (fun k => cham_tok hr hT (qU k))
      (fun k => by
        obtain ⟨i₀, hi₀, hs⟩ := st k
        refine ⟨i₀, hi₀, fun i hi => ?_⟩
        have := hs i hi
        have e2 : A (k + 1) = A k + shift r E Z (q k) := rfl
        have e4 : q (k + 1) = nxt r (up r) (dn r) E Z (q k) := rfl
        simp only
        rw [e2, e4]; omega)
      (fun k => by simp only [qL])
      (fun k k' hk hk' e => by
        refine qI k k' hk hk' ?_
        have u := qU k
        have u' := qU k'
        have ez := e (r + 1) (by omega)
        simp only [tok] at ez
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at ez
        refine site_inj hr (hI _ u.1) (hI _ u'.1) ?_ ?_ (by omega) fun i hi => ?_
        · have := u.2.2; omega
        · have := u'.2.2; omega
        · have := e (i + 1) (by omega)
          simp only [tok_succ _ _ hi] at this
          exact this)
      (fun k => by rw [AL, es]) (by exact_mod_cast congrArg (Nat.cast (R := Int)) hmod)
    refine ⟨G, src, c1, fun x => ?_⟩
    rw [c3]
    constructor
    · rintro ⟨k, _, B, e⟩; exact ⟨q k, qU k, B, e⟩
    · rintro ⟨p, hp, B, e⟩
      obtain ⟨k, hk, rfl⟩ := (qS p).1 hp
      exact ⟨k, hk, B, e⟩

end Flash
