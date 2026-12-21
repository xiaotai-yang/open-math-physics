import JointAreaLaws.Normalize.Amplitude

/-! Rational entries of a closed matrix product and the product obtained by sandwiching a factored observable. The equations hold for a single group as well as for longer chains. -/
noncomputable section
namespace JointAreaLaws.Ribbon
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Lower
variable {X Y I J K : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype K]
abbrev Tile (J X : Type) := J → J → X → X → Gaussian

def matrix (F : X → X → Gaussian) : Op X := Matrix.of fun a b => value (F a b)
def complex (T : Tile J X) : Loop.Tile J X := fun a b => matrix (T a b)
def eval (s : Equiv.Perm I) (T : I → Tile J X) := Loop.evaluate s fun i => complex (T i)
def conjugate (T : Tile J X) (A : X → X → Gaussian) : Tile (J × J) X :=
  fun j k x y => ∑ u : X,∑ v : X,
    Gaussian.times (Gaussian.times (T j.1 k.1 x u) (A u v)) (Gaussian.conj (T j.2 k.2 y v))

omit [Fintype X] [DecidableEq X] in
theorem entry (s : Equiv.Perm I) (T : I → Tile J X) (x y : I → X) :
    eval s T x y = Loop.value s fun i => Matrix.of fun a b => value (T i a b (x i) (y i)) := by
  simp only [eval,Loop.evaluate,Loop.value,Matrix.sum_apply,tensor_entry,complex,matrix,of_apply]

omit [DecidableEq X] [Fintype J] in
theorem conjugate_entry (T : Tile J X) (A : X → X → Gaussian) :
    complex (conjugate T A) =
      Loop.product (fun j k => complex T j k * matrix A) (Loop.adj (complex T)) := by
  funext j k
  ext x y
  simp only [complex,conjugate,matrix,Loop.product,Loop.adj,Matrix.mul_apply,of_apply,
    Gaussian.sum,Gaussian.value_times,Gaussian.value_conj,conjTranspose_apply,Finset.sum_mul]
  rw [sum_comm]

omit [DecidableEq X] in
theorem conjugate_eq (s : Equiv.Perm I) (T : I → Tile J X) (A : I → X → X → Gaussian) :
    eval s (fun i => conjugate (T i) (A i)) =
      eval s T * tensor (fun i => matrix (A i)) * (eval s T)ᴴ := by
  simp only [eval,conjugate_entry]
  rw [Loop.evaluate_product,Loop.evaluate_adj]
  congr 1
  rw [Loop.evaluate,Loop.evaluate,Matrix.sum_mul]
  exact sum_congr rfl fun _ _ => (tensor_mul ..).symm

def weave (x y : X × X × X) := (x.1,x.2.2,y.2.1)
def material (s : Equiv.Perm I) (T : I → Tile J (X × X × X)) :=
  renameOp (Loop.order s X X X) (eval s T)

theorem material_entry (s : Equiv.Perm I) (T : I → Tile J (X × X × X)) (x y : I → X × X × X) :
    material s T x y = Loop.value s fun i => Matrix.of fun a b =>
      value (T i a b (weave (x i) (x (s i))) (weave (y i) (y (s i)))) :=
  entry s T (Loop.order s X X X x) (Loop.order s X X X y)

theorem sandwich (s : Equiv.Perm I) (T : I → Tile J (X × X × X))
    (A : I → (X × X × X) → (X × X × X) → Gaussian) :
    material s (fun i => conjugate (T i) (A i)) =
      material s T * Rates.relocate s (fun i => matrix (A i)) * (material s T)ᴴ := by
  rw [material,material,conjugate_eq,map_mul,map_mul,embed_star];rfl


end JointAreaLaws.Ribbon
