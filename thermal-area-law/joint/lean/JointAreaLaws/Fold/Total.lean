import JointAreaLaws.Fold.Reader

/-! The total contraction is short enough to serve as local input, including its signed common exponent. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I H A : Type} [Format A] {X J : I → Type} [∀ i,Fintype (J i)]
    {C : Context I} {D : Context H} {f : H → I}
    {a : ∀ i,X i → A} {e : ∀ i,Code.Order (J i)} {p r n : I → ℕ}
    {W : ∀ i,X i → X i → Block (J i)}
variable [∀ i,Nonempty (J i)] {x : ∀ i,Fin (n i) → X i}

def closeAll (W : ∀ i,X i → X i → Block (J i)) (p : I → ℕ)
    (x : ∀ i,Fin (n i) → X i) (i : I) :=
  product (W i) (p i) (forward (W i) (p i) (List.ofFn (x i)))

theorem Routine.size (h : Routine C a e p W) (hc : Caps C.r a p W)
    (hn : Size C.r n) (x : ∀ i,Fin (n i) → X i) :
    Size C.r fun i => Code.pack (e i) (closeAll W p x i) := by
  let S i := forward (W i) (p i) (List.ofFn (x i))
  have hb := hc.summary (u := S) e hn (l := fun i => List.ofFn (x i))
    (fun _ => forward_correct _ _ _) fun _ => List.length_ofFn.le
  let D := C.add (fun i => store a e i (S i)) hb
  have hh : Calc D (fun i => store a e i (S i)) := C.read _ hb
  have he : Extension C D id := C.extendsBy _ hb
  exact Calc.size (C := D) ((h.lift he).close (s := S) hh)


end JointAreaLaws.Fold
