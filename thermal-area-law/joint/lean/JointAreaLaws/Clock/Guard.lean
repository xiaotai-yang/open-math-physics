import JointAreaLaws.Clock.Payload

/-! The last compared digit is the branch bit. The spare cell keeps
the first position fixed even on edges that inspect the first bit. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Core Tree Equiv
set_option synthInstance.maxSize 512

variable {R : Type} {m n : ℕ}

def index : Edge m n → Pos m
  | .inr (.inr (.inr u)) => u.1.succ
  | _ => Fin.last m

def order (e : Edge m n) : Perm (Pos m) := swap (Fin.last m) (index e)

@[simp] theorem order_last (e : Edge m n) : order e (Fin.last m) = index e := swap_apply_left _ _

@[simp] theorem order_zero (e : Edge m n) : order e 0 = 0 := by
  rcases e with i|(_|(_|u))
  all_goals simp only [order,index,swap_self,Equiv.refl_apply]
  rw [swap_apply_of_ne_of_ne (show (0:Fin (m+1)) ≠ Fin.last m by
    intro h; have ht := congrArg Fin.val h; rw [Fin.val_zero,Fin.val_last] at ht;have := u.1.isLt;omega) (Ne.symm (Fin.succ_ne_zero _))]

theorem order_plain {e : Edge m n} (h : splitEdge e = false) : order e = 1 := by
  rcases e with i|(_|(_|u)) <;> first | contradiction | (simp [order,index];rfl)

def guard : Edge m n → Digit → Digit → Prop
  | .inr (.inr (.inr u)),x,y => x = (true,color u) ∧ y = (false,false)
  | _,_,_ => True

instance (e : Edge m n) (x y) : Decidable (guard e x y) := by
  rcases e with i|(_|(_|u)) <;> simp only [guard] <;> infer_instance

def rawGuard (e : Joint R m n) (x : Book R m n) :=
  guard e.2 (x (up e) (index e.2)) (x (down e) (index e.2))

instance (e : Joint R m n) (x : Book R m n) : Decidable (rawGuard e x) := by
  unfold rawGuard;infer_instance

theorem proper_word {x : Book R m n} (hx : proper (alphabet m) x) (v : Slot R m n) :
    x v = empty m ∨ ∃ i,write i = x v ∧ allowed v.2 i := hx v

theorem guard_needed {x : Book R m n} {e} (h : openEdge (alphabet m) e x) : rawGuard e x := by
  rcases e with ⟨r,i|(_|(_|u))⟩ <;> try exact True.intro
  let e := ((r,link u) : Joint R m n)
  obtain ⟨ht,i,hi,hh⟩ := h.resolve_left (by simp [splitEdge])
  change x (down e) = empty m at ht
  change write i = x (up e) at hi
  change belongs (child u) i at hh
  change x (up e) u.1.succ = (true,color u) ∧ x (down e) u.1.succ = (false,false)
  rw [ht,← hi,write_succ,((belongs_child _ _).mp hh).2]
  exact ⟨rfl,rfl⟩

theorem guard_forward {x : Book R m n} {e : Joint R m n}
    (hx : proper (alphabet m) x) (hg : rawGuard e x) :
    openEdge (alphabet m) e x := by
  rcases e with ⟨r,i|(_|(_|u))⟩ <;> try exact Or.inl rfl
  let e : Joint R m n := (r,link u)
  change x (up e) u.1.succ = (true,color u) ∧ x (down e) u.1.succ = (false,false) at hg
  obtain ⟨h₁,h₂⟩ := hg
  rcases proper_word hx (up e) with hv|⟨i,hi,he⟩
  · rw [hv,blank_at] at h₁;cases h₁
  rw [← hi,write_succ] at h₁
  rcases proper_word hx (down e) with hv|⟨j,hj,_⟩
  · exact Or.inr ⟨hv,i,hi,(belongs_child _ _).mpr ⟨he,congrArg Prod.snd h₁⟩⟩
  rw [← hj,write_succ] at h₂;cases h₂

variable [DecidableEq R]

theorem guard_backward {x : Book R m n} {e : Joint R m n}
    (hx : proper (alphabet m) (swapAt e x)) (hg : rawGuard e x) :
    openEdge (alphabet m) e x := by
  rcases e with ⟨r,i|(_|(_|u))⟩ <;> try exact Or.inl rfl
  let e : Joint R m n := (r,link u)
  change proper (alphabet m) (swapAt e x) at hx
  change x (up e) u.1.succ = (true,color u) ∧ x (down e) u.1.succ = (false,false) at hg
  obtain ⟨h₁,h₂⟩ := hg
  rw [← swap_down e x] at h₁
  rw [← swap_up e x] at h₂
  rcases proper_word hx (down e) with hv|⟨i,hi,he⟩
  · rw [hv,blank_at] at h₁;cases h₁
  rcases proper_word hx (up e) with hv|⟨j,hj,_⟩
  · rw [swap_up] at hv;rw [swap_down] at hi
    exact Or.inr ⟨hv,i,hi,he⟩
  rw [← hj,write_succ] at h₂;cases h₂

def sameFull (a b : Digit) := a.1 = true ∧ a = b
instance (a b : Digit) : Decidable (sameFull a b) := by unfold sameFull;infer_instance

def equalAt (e : Joint R m n) (x : Book R m n) :=
  ∀ i, sameFull (x (up e) i) (x (down e) i)

instance (e : Joint R m n) (x : Book R m n) : Decidable (equalAt e x) := by
  unfold equalAt;infer_instance

omit [DecidableEq R] in
theorem no_equal {x : Book R m n} (h : unique (alphabet m) x) (e : Joint R m n) :
    ¬ equalAt e x := by
  intro he
  apply distinct e
  apply h (up e) (down e) rfl (funext fun i => (he i).2)
  intro hh
  have ht := (he 0).1
  rw [hh] at ht;contradiction

omit [DecidableEq R] in
theorem detect {r : R} {e : Fin n} {x : Book R m n}
    (h : (alphabet m).collision (bank x r) e) : equalAt (r,aisle e) x := by
  obtain ⟨⟨i,hi⟩,he⟩ := h
  intro j
  change sameFull (bank x r e.castSucc j) (bank x r e.succ j)
  rw [← he,← hi]
  exact ⟨rfl,rfl⟩

end JointAreaLaws.Clock
