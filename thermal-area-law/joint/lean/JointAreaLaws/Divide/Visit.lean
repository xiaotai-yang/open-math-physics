import JointAreaLaws.Divide.Control

/-! One internal call. It consumes the left input before the right input, then supplies the child results in that same order to the merge routine. -/
noncomputable section
namespace JointAreaLaws.Divide
open Bits Code Code.Script Kernel
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Program
variable {P : Program} {h x y z v u w : Word} {m n r s t : ℕ}

def Visit (P : Program) (x y : Word) (n : ℕ) :=
  ∀ a b c d,P.Reach (state (true::true::(x++a)) b c d)
    (state (true::false::(y++a)) b c d) n

theorem Visit.mono (h : P.Visit x y n) (hn : n ≤ m) : P.Visit x y m :=
  fun _ _ _ _ => (h _ _ _ _).mono hn

theorem Visit.prefix (h : P.Visit x y n) : Prefix P.main x y (n+12) := run h

theorem visit_one (h : Prefix P.leaf (false::x) y m) :
    P.Visit (false::x) y (m+7) := by
  intro a b c d
  have he := (h a b c d).seq (ret_steps _ _ _ _)
  exact (entering (P := P) (he.no _ (test := peek) rfl)).mono (by omega)

theorem descend (hf : Prefix P.fork (true::h) (z++z) r)
    (hg : Grab P.header false true z s) (a b c d : Word) :
    P.Reach (state (true::true::((true::h)++a)) b c d)
      (state (true::true::(z++a)) b (slot z c) (true::false::d)) (r+s+10) := by
  have h₁ := hf a b c d
  rw [List.append_assoc] at h₁
  have h₂ : Steps (mark false true) (state (z++(z++a)) b c d)
      (state (z++(z++a)) b (false::c) d) 1 := instruction _ _ _ _ _
  have h₃ := hg (z++a) b (false::c) d
  have ht := h₁.seq (h₂.seq (h₃.seq (call_steps false (z++a) b (slot z c) d)))
  exact (entering (P := P) (ht.yes _ (test := peek) rfl)).mono (by omega)

theorem middle (hs : Grab P.save true false v t) (z a b c d : Word) :
    P.Reach (state (true::false::(v++a)) b (slot z c) (true::false::d))
      (state (true::true::(z++a)) (slot v b) c (true::true::d))
      (t+3*z.length+15) := by
  have h₁ : Steps popD (state (v++a) b (slot z c) (false::d))
      (state (v++a) b (slot z c) d) 1 := instruction _ _ _ _ _
  have h₂ : Steps (mark true false) (state (v++a) b (slot z c) d)
      (state (v++a) (false::b) (slot z c) d) 1 := instruction _ _ _ _ _
  have h₃ := (loadC_steps z a (slot v b) c d).seq (call_steps true _ _ _ _)
  exact (first (P := P) (h₁.seq (h₂.seq ((hs a _ _ d).seq h₃)))).mono (by omega)

theorem unite (hu : Prefix P.merge (v++u) w m) (a b c d : Word) :
    P.Reach (state (true::false::(u++a)) (slot v b) c (true::true::d))
      (state (true::false::(w++a)) b c d)
      (m+3*v.length+12) := by
  have h₁ : Steps popD (state (u++a) (slot v b) c (true::d))
      (state (u++a) (slot v b) c d) 1 := instruction _ _ _ _ _
  have h₂ := hu a b c d
  rw [List.append_assoc] at h₂
  have h₃ := (loadB_steps v (u++a) b c d).seq (h₂.seq (ret_steps _ _ _ _))
  exact (second (P := P) (h₁.seq h₃)).mono (by omega)

theorem visit_both (hf : Prefix P.fork (true::h) (z++z) r)
    (hg : Grab P.header false true z s) (hs : Grab P.save true false v t)
    (hu : Prefix P.merge (v++u) w m)
    {i j : ℕ} (hl : P.Visit (z++x) v i) (hr : P.Visit (z++y) u j) :
    P.Visit ((true::h)++(x++y)) w (i+j+(r+s+t+m+3*z.length+3*v.length+37)) := by
  intro a b c d
  rw [List.append_assoc,List.append_assoc]
  have h₁ := descend hf hg (x++(y++a)) b c d
  have h₂ := hl (y++a) b (slot z c) (true::false::d)
  have h₃ := middle hs z (y++a) b c d
  have h₄ := hr a (slot v b) c (true::true::d)
  rw [List.append_assoc] at h₂ h₄
  exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans (unite hu a b c d))))).mono (by omega)
end Program


end JointAreaLaws.Divide
