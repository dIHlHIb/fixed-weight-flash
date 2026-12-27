import Flash.Balance
import Flash.Words
/-!
# Lifting a cycle of anchored words to a cyclic code

The cycle has period `L`, the anchor advances by `s ≡ 1 (mod n)` in one round. After `n` rounds
the word returns and every anchored word has occurred with every anchor.
-/
namespace Flash

theorem euclid_mod {n i j : Nat} {s x : Int} (hi : i < n) (hj : j < n) (hs : s % n = 1 % n)
    (h : (i * s + x) % n = (j * s + x) % n) : i = j := by
  have h1 : ∀ k : Nat, ((k : Int) * s) % n = k % n := by
    intro k
    rw [Int.mul_emod, hs, ← Int.mul_emod, Int.mul_one]
  have h2 : (i * s + x - x) % n = (j * s + x - x) % n := by rw [Int.sub_emod, h, ← Int.sub_emod]
  rw [Int.add_sub_cancel, Int.add_sub_cancel, h1, h1] at h2
  have := eq_of_mod h2 (by omega) (by omega)
  omega

theorem lift {n w L : Nat} (hw : 2 ≤ w) (hn : 2 ≤ n) (hL : 0 < L) {t : Nat → Vec} {A z : Nat → Int}
    {s : Int} (ch : ∀ k, Cham w n (t k) (z k))
    (st : ∀ k, ∃ i₀, i₀ < w ∧ ∀ i, i < w →
      A (k + 1) + t (k + 1) i = A k + t k i + if i = i₀ then 1 else 0)
    (per : ∀ k, t (k + L) = t k) (inj : ∀ k k', k < L → k' < L → (∀ i, i < w → t k i = t k' i) → k = k')
    (hA : ∀ k, A (k + L) = A k + s) (hs : s % n = 1 % n) :
    ∃ G src, IsCode n w G src ∧ G.length = n * L ∧
      (∀ a, a ∈ G ↔ ∃ k, k < L ∧ ∃ B : Int, a = word n w (fun i => B + t k i)) := by
  classical
  let W : Nat → Word := fun k => word n w (fun i => A k + t k i)
  have perm : ∀ i k, t (k + i * L) = t k ∧ A (k + i * L) = i * s + A k := by
    intro i
    induction i with
    | zero => intro k; simp
    | succ i ih =>
      intro k
      have e : k + (i + 1) * L = k + i * L + L := by rw [Nat.succ_mul]; omega
      rw [e, per, hA, (ih k).1, (ih k).2]
      refine ⟨rfl, ?_⟩
      rw [Int.natCast_add, Int.add_mul]; simp; omega
  have split : ∀ k, k % L < L ∧ k % L + (k / L) * L = k := by
    intro k
    refine ⟨Nat.mod_lt _ hL, ?_⟩
    have := Nat.div_add_mod k L
    rw [Nat.mul_comm] at this; omega
  have hN : 0 < n * L := Nat.mul_pos (by omega) hL
  have wrap : W (n * L) = W 0 := by
    have := perm n 0
    rw [Nat.zero_add] at this
    simp only [W]
    refine word_congr fun i _ => ?_
    rw [this.1, this.2, show (n : Int) * s + A 0 + t 0 i = A 0 + t 0 i + n * s by omega,
      Int.add_mul_emod_self_left]
  obtain ⟨src', hsrc⟩ := Classical.axiomOfChoice st
  refine ⟨(List.range (n * L)).map W,
    (List.range (n * L)).map fun k => ((A k + t k (src' k)) % n).toNat, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using hN
  · refine nodup_map (nodup_range _) fun k hk k' hk' e => ?_
    rw [List.mem_range] at hk hk'
    obtain ⟨e1, e2⟩ := word_inj hw (ch k) (ch k') e
    obtain ⟨a1, a2⟩ := split k
    obtain ⟨b1, b2⟩ := split k'
    have d1 : k / L < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have d2 : k' / L < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk')
    have p1 := perm (k / L) (k % L)
    have p2 := perm (k' / L) (k' % L)
    rw [a2] at p1
    rw [b2] at p2
    have c : k % L = k' % L := inj _ _ a1 b1 fun i hi => by rw [← p1.1, ← p2.1]; exact e2 i hi
    rw [p1.2, p2.2, c] at e1
    have := euclid_mod d1 d2 hs e1
    rw [← a2, ← b2, c, this]
  · intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    exact word_isWord (by omega) ((ch k).conf _)
  · simp
  · intro k hk
    rw [List.length_map, List.length_range] at hk ⊢
    refine ⟨W k, W (k + 1), ((A k + t k (src' k)) % n).toNat, by simp [hk], ?_, by simp [hk], ?_⟩
    · have hm := Nat.mod_lt (k + 1) hN
      simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some']
      by_cases e : k + 1 < n * L
      · rw [Nat.mod_eq_of_lt e]
      · have : k + 1 = n * L := by omega
        rw [this, Nat.mod_self, wrap]
    · exact word_push hw ((ch k).conf _) ((ch (k + 1)).conf _) (hsrc k).1 (hsrc k).2
  · simp
  · intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨k, _, rfl⟩
      obtain ⟨a1, a2⟩ := split k
      have p1 := perm (k / L) (k % L)
      rw [a2] at p1
      exact ⟨k % L, a1, A k, by simp only [W]; rw [p1.1]⟩
    · rintro ⟨k, hk, B, rfl⟩
      have c1 := cell_lt (show 0 < n by omega) (B - A k)
      have c2 := cell_eq (show 0 < n by omega) (B - A k)
      generalize ((B - A k) % n).toNat = i at c1 c2
      refine ⟨k + i * L, ?_, ?_⟩
      · rw [List.mem_range]
        have := Nat.mul_le_mul_right L (show i + 1 ≤ n by omega)
        rw [Nat.succ_mul] at this; omega
      · simp only [W]
        rw [(perm i k).1, (perm i k).2]
        refine word_congr fun j _ => ?_
        have h1 : ((i : Int) * s) % n = (B - A k) % n := by
          rw [Int.mul_emod, hs, ← Int.mul_emod, Int.mul_one, c2, Int.emod_emod]
        rw [show (i : Int) * s + A k + t k j = i * s + (A k + t k j) by omega, Int.add_emod, h1,
          ← Int.add_emod]
        congr 1; omega

end Flash
