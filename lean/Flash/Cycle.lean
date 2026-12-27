import Flash.Basics
/-!
# Cycles of a successor function, and merging two of them
-/
namespace Flash

variable {α : Type}

/-- `Path f a l b`: the list `l` starts at `a`, ends at `b`, and each entry is `f` of the one before. -/
inductive Path (f : α → α) : α → List α → α → Prop
  | one (a : α) : Path f a [a] a
  | cons {a : α} {l : List α} {b : α} : Path f (f a) l b → Path f a (a :: l) b

namespace Path
variable {f g : α → α}

theorem end_mem {a b : α} {l : List α} (h : Path f a l b) : b ∈ l := by
  induction h with
  | one a => simp
  | cons _ ih => exact List.mem_cons_of_mem _ ih

theorem start_mem {a b : α} {l : List α} (h : Path f a l b) : a ∈ l := by
  cases h <;> simp

theorem append {a b c : α} {l m : List α} (h : Path f a l b) (k : Path f (f b) m c) :
    Path f a (l ++ m) c := by
  induction h with
  | one a => exact .cons k
  | cons _ ih => exact .cons (ih k)

theorem congr {a b : α} {l : List α} (h : Path f a l b) (nd : l.Nodup)
    (e : ∀ x ∈ l, x ≠ b → g x = f x) : Path g a l b := by
  induction h with
  | one a => exact .one a
  | @cons a l b h ih =>
    have nd' := List.nodup_cons.1 nd
    have hab : a ≠ b := fun e => nd'.1 (e ▸ h.end_mem)
    have := e a (by simp) hab
    refine .cons ?_
    rw [this]
    exact ih nd'.2 (fun x hx hb => e x (List.mem_cons_of_mem _ hx) hb)

theorem inv {a b : α} {l : List α} (h : Path f a l b) :
    ∃ m, l = a :: m ∧ ((m = [] ∧ b = a) ∨ Path f (f a) m b) := by
  cases h with
  | one => exact ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩
  | cons h => exact ⟨_, rfl, .inr h⟩

theorem split {c b : α} {l₁ l₂ : List α} : ∀ {a : α}, Path f a (l₁ ++ c :: l₂) b →
    Path f a (l₁ ++ [c]) c ∧ ((l₂ = [] ∧ b = c) ∨ Path f (f c) l₂ b) := by
  induction l₁ with
  | nil =>
    intro a h
    obtain ⟨m, e, h⟩ := h.inv
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨.one _, h⟩
  | cons x l₁ ih =>
    intro a h
    obtain ⟨m, e, h⟩ := h.inv
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases h with ⟨h, _⟩ | h
    · simp at h
    · exact ⟨.cons (ih h).1, (ih h).2⟩

end Path

/-- There is a simple path from `a` to `b` whose set of vertices is `S`. -/
def Seg (f : α → α) (a b : α) (S : α → Prop) : Prop :=
  ∃ l, Path f a l b ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ S x

namespace Seg
variable {f g : α → α}

theorem one (a : α) {S : α → Prop} (h : ∀ x, x = a ↔ S x) : Seg f a a S :=
  ⟨[a], .one a, by simp, by simpa using h⟩

theorem append {a b c : α} {S T U : α → Prop} (h : Seg f a b S) (k : Seg f (f b) c T)
    (d : ∀ x, S x → T x → False) (u : ∀ x, (S x ∨ T x) ↔ U x) : Seg f a c U := by
  obtain ⟨l, p, nl, ml⟩ := h
  obtain ⟨m, q, nm, mm⟩ := k
  refine ⟨l ++ m, p.append q, ?_, fun x => ?_⟩
  · refine nodup_append.2 ⟨nl, nm, ?_⟩
    intro x hx y hy e
    exact d x ((ml x).1 hx) ((mm x).1 (e ▸ hy))
  · rw [List.mem_append, ml, mm]; exact u x

theorem iff {a b : α} {S T : α → Prop} (h : Seg f a b S) (u : ∀ x, S x ↔ T x) : Seg f a b T := by
  obtain ⟨l, p, nl, ml⟩ := h
  exact ⟨l, p, nl, fun x => (ml x).trans (u x)⟩

/-- A cycle opened at `a` can be opened at every other of its vertices. -/
theorem rotate {a c : α} {S : α → Prop} (h : Seg f (f a) a S) (hc : S c) : Seg f (f c) c S := by
  obtain ⟨l, p, nl, ml⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((ml c).2 hc)
  obtain ⟨p₁, h | p₂⟩ := p.split
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, p, nl, ml⟩
  · refine ⟨l₂ ++ (l₁ ++ [c]), p₂.append p₁, ?_, fun x => ?_⟩
    · have : (l₂ ++ (l₁ ++ [c])).Perm (l₁ ++ c :: l₂) := by
        have h1 : (l₂ ++ (l₁ ++ [c])).Perm ((l₁ ++ [c]) ++ l₂) := List.perm_append_comm
        simpa using h1
      exact this.nodup_iff.2 nl
    · rw [← ml]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

end Seg

/-- `Skip f s D d`: starting at `s` the function runs through the list `D` and then reaches `d`. -/
inductive Skip (f : α → α) : α → List α → α → Prop
  | nil (s : α) : Skip f s [] s
  | cons {s : α} {D : List α} {d : α} : Skip f (f s) D d → Skip f s (s :: D) d

theorem Skip.append {f : α → α} {s d e : α} {D D' : List α} (h : Skip f s D d) (k : Skip f d D' e) :
    Skip f s (D ++ D') e := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

theorem Skip.path {f : α → α} {s d c : α} {D l : List α} (h : Skip f s D d) (p : Path f s l c)
    (hc : c ∉ D) : ∃ l', l = D ++ l' ∧ Path f d l' c := by
  induction h generalizing l with
  | nil => exact ⟨l, rfl, p⟩
  | @cons s D d _ ih =>
    cases p with
    | one => simp at hc
    | cons p =>
      obtain ⟨l', rfl, q⟩ := ih p (fun h => hc (List.mem_cons_of_mem _ h))
      exact ⟨l', rfl, q⟩

/-- Two disjoint cycles of `f` with vertex sets `S₁`, `S₂`. In the first the step out of `a` is cut,
in the second the part `D` between `c` and `d` is dropped. If `g` sends `a` to `d`, `c` to the old
successor of `a`, and agrees with `f` elsewhere, the rest is one cycle of `g`. -/
theorem merge {f g : α → α} {S₁ S₂ S : α → Prop} {a c d : α} {D : List α}
    (h₁ : Seg f (f a) a S₁) (h₂ : Seg f (f c) c S₂) (disj : ∀ x, S₁ x → S₂ x → False)
    (sk : Skip f (f c) D d) (cD : c ∉ D) (hS : ∀ x, (S₁ x ∨ (S₂ x ∧ x ∉ D)) ↔ S x)
    (g₁ : ∀ x, S₁ x → x ≠ a → g x = f x) (g₂ : ∀ x, S₂ x → x ∉ D → x ≠ c → g x = f x)
    (ga : g a = d) (gc : g c = f a) : Seg g (g c) c S := by
  obtain ⟨l₁, p₁, n₁, m₁⟩ := h₁
  obtain ⟨l₂, p₂, n₂, m₂⟩ := h₂
  obtain ⟨l, rfl, p⟩ := sk.path p₂ cD
  have n₂' := nodup_append.1 n₂
  have ml : ∀ x, x ∈ l ↔ S₂ x ∧ x ∉ D := by
    intro x
    rw [← m₂, List.mem_append]
    constructor
    · intro h; exact ⟨.inr h, fun k => n₂'.2.2 x k x h rfl⟩
    · rintro ⟨h | h, k⟩
      · exact absurd h k
      · exact h
  have q₁ : Path g (f a) l₁ a := p₁.congr n₁ (fun x hx => g₁ x ((m₁ x).1 hx))
  have q₂ : Path g d l c := p.congr n₂'.2.1 (fun x hx => g₂ x ((ml x).1 hx).1 ((ml x).1 hx).2)
  refine Seg.append (S := S₁) (T := fun x => S₂ x ∧ x ∉ D) ⟨l₁, gc ▸ q₁, n₁, m₁⟩
    ⟨l, by rw [ga]; exact q₂, n₂'.2.1, ml⟩ ?_ hS
  intro x h k
  exact disj x h k.1

end Flash
