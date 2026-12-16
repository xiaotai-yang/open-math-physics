import Gibbs.FilteredList.Partner

/-! # The exact letters used in the local expansion, enlarged by the cutoff tests -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

abbrev Index (B : Bins r δ) := Axis × Bool × Option ↥B.points

def seed (B : Bins r δ) (D : Energy μ) (P : Op μ) (T : ℝ) (o : Option ↥B.points) : Op μ :=
  match o with
  | none => cut D P T
  | some u => letter B D P u.val

def atSite (B : Bins r δ) (T : ℝ) (H : Sample d) (z : H.sites) (i : Index B) :=
  let A := seed B H.energy (onsite H.sites (z,i.1)) T i.2.2
  if i.2.1 then flip H.energy A else A

def list (B : Bins r δ) (T : ℝ) (H : Sample d) (i : ↥H.sites × Index B) :=
  atSite B T H i.1 i.2

def right (B : Bins r δ) (T : ℝ) (H : Sample d) (i : ↥H.sites × Index B) :=
  H.energy.slide (1/2) (list B T H i)

theorem reverse (B : Bins r δ) (T : ℝ) (H : Sample d) (z : H.sites)
    (a : Axis) (b : Bool) (o : Option ↥B.points) :
    (right B T H (z,a,b,o))ᴴ = list B T H (z,a,!b,o) := by
  change flip H.energy (list B T H (z,a,b,o)) = _
  cases b
  · rfl
  exact involutive _ _

lemma is_packet (B : Bins r δ) (T : ℝ) (H : Sample d) (z : H.sites) (a : Axis)
    (u : ↥B.points) :
    list B T H (z,a,false,some u) = letter B H.energy (onsite _ (z,a)) u.val := rfl

end Gibbs.FilteredList
