import JointAreaLaws.Ribbon.Marker

/-! Exact Gaussian rational cycles for the bare heat operator and for an inserted probe. One fixed pair label suffices for probes on a disconnected support. -/
noncomputable section
namespace JointAreaLaws.Ribbon
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

abbrev Face (j : Job M d R t) := Panel d R (width j)
abbrev Chain (j : Job M d R t) (J : Type) := Place j → Tile J (Face j)
abbrev Index (d t : ℕ) (J : Type) := Pairing d t × J × J

open scoped Classical in
def indicator (P : Prop) := if P then Gaussian.real 1 else 0

@[simp] theorem indicator_eq (P : Prop) : value (indicator P) = truth P := by
  by_cases h : P <;> simp [indicator,h]

theorem indicator_code {P : I → Prop} (h : Check C P) : Calc C fun i => indicator (P i) := by
  classical
  exact h.select (Calc.const _ _) (Calc.const _ _)

variable {A : Type} [Fintype A] [DecidableEq A]

def element (j : Job M d R t) (a : Place j) (O : Observable j.Λ t) (u : Pairing d t)
    (x y : Face j) := indicator
      ((∀ r,lit j.Λ (sites O.support) u a 1 x.1 y.1 r) ∧
       (∀ r,lit j.Λ (sites O.support) u a 2 x.2.1 y.2.1 r) ∧
       (∀ r,lit j.Λ (sites O.support) u (finRotate _ a) 0 x.2.2 y.2.2 r))

theorem element_eq (j : Job M d R t) (a : Place j) (O : Observable j.Λ t) (u : Pairing d t) :
    matrix (element j a O u) = insertion j (sites O.support) u a (finRotate _ a) := by
  ext x y
  simp only [matrix,element,Matrix.of_apply,indicator_eq,insertion,kroneckerMap_apply,
    section_entry,truth_mul]

def result (j : Job M d R t) (T : Chain j A) : Op (System j) :=
  material (finRotate _) T

def decorate (j : Job M d R t) (O : Observable j.Λ t) (T : Chain j A) : Chain j (Index d t A) :=
  fun i => label i (fun u => (O.table j.p).probe d j.p u)
    (fun u => conjugate (T i) (element j i O u))

omit [DecidableEq A] in
theorem decorate_eq (j : Job M d R t) (O : Observable j.Λ t) (T : Chain j A) (hr : 0 < R) :
    result j (decorate j O T) =
      result j T * onFactor (Packing.layout j.Λ (geometry j hr)) (fixedProbe t j.p O.support O.V)
        * (result j T)ᴴ := by
  let c (u : Pairing d t) := (O.table j.p).probe d j.p u
  let W (u : Pairing d t) (i : Place j) := conjugate (T i) (element j i O u)
  have he := material_sum (Normalize.row_pos j) c W
  refine he.trans ?_
  rw [observable_expansion _ O.limited,map_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]
  have ht := sandwich (finRotate (rows j)) T (fun i => element j i O u)
  simp only [element_eq] at ht
  rw [insertion_eq _ _ _ hr] at ht
  exact congrArg (fun P => value (c u) • P) ht

namespace Source
variable (U : Device C T f X B) (W : U.pool.Arrays K)

def cycle (i : I) : Chain (f i) (Pool.Virtual (K i)) :=
  fun a j k x y => W i (U.input i a) (U.input i (finRotate _ a)) ((j,k),x,y)

omit [∀ i,DecidableEq (K i)] in
theorem result_eq (i : I) : result (f i) (cycle U W i) = Output.Line.material U.pool U.input W i := rfl

omit [∀ i,DecidableEq (K i)] in
theorem inserted_eq (O : ∀ i,Observable (f i).Λ t) (i : I) :
    result (f i) (decorate (f i) (O i) (cycle U W i)) =
      result (f i) (cycle U W i) * U.obs O i * (result (f i) (cycle U W i))ᴴ :=
  decorate_eq _ _ _ U.ok.radius
end Source


end JointAreaLaws.Ribbon
