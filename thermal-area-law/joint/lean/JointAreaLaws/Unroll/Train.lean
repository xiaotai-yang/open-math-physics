import JointAreaLaws.Unroll.Block
import JointAreaLaws.Unroll.Boundary

/-! A concrete train on the original doubled sites. The virtual width includes two copies of the closing bond. Either boundary alone may coincide with a group boundary. -/
noncomputable section
namespace JointAreaLaws.Unroll
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Ribbon
variable {d R t : ℕ} {M : Mode} (j : Job M d R t)

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

abbrev OpenBond (j : Job M d R t) (A : Type) := Bond j A × Bond j A

def capSize (j : Job M d R t) (A : Type) [Fintype A] := Fintype.card (OpenBond j A)
def offset (j : Job M d R t) (A : Type) [Fintype A] := capSize j A-1

omit [DecidableEq A] in
theorem cap_eq : offset j A + 1 = capSize j A := by
  have hh : 0 < capSize j A := Fintype.card_pos
  unfold offset;omega

def decode (e : Code.Order (OpenBond j A)) : Fin (offset j A+1) ≃ OpenBond j A :=
  (finCongr (cap_eq (A := A) j)).trans e.symm

omit [DecidableEq A] in
theorem decode_index (e : Code.Order (OpenBond j A)) (i : Fin (offset j A+1)) :
    (e (decode j e i)).val = i.val := by
  exact congrArg Fin.val (Equiv.apply_symm_apply e ((finCongr (cap_eq (A := A) j)) i))

variable (hr : 0 < R) (q : ℚ) (P : Chain j A) (e : Code.Order (OpenBond j A))

def train : Train j.Λ where
  width := offset j A
  tensor i a b r s := openEntry i (raw j hr q P i a.val b.val) (decode j e r) (decode j e s)

theorem bond_eq : (train j hr q P e).bond = capSize j A := cap_eq j

theorem slices (x y : j.Λ.Config) (i : Fin j.n) :
    (train j hr q P e).slice x y i =
      renameOp (decode j e) (border i (slice j hr q P x y i)) := by
  rw [slice,← open_eq];rfl

theorem amplitude : (train j hr q P e).amplitude = Normalize.output j hr q (result j P) := by
  ext x y
  let F := fun i => border i (slice j hr q P x y i)
  have he : (List.ofFn ((train j hr q P e).slice x y)).prod =
      renameOp (decode j e) (List.ofFn F).prod := by
    rw [map_list_prod,List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext (slices j hr q P e x y)))
  rw [Train.amplitude,Matrix.of_apply,he]
  let i := decode j e ⟨0,Nat.succ_pos _⟩
  change (List.ofFn F).prod i i = _
  exact (border_product j.npos (slice j hr q P x y) i i).trans (trace_eq j hr q P x y)


end JointAreaLaws.Unroll
