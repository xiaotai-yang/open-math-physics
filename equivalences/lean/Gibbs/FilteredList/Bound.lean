import Gibbs.FilteredList.List

/-! # Uniform norms on the full closed list -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

def bound (T : ℝ) := base + moveCost T

lemma bound_pos (p : 0 ≤ T) : 0 < bound T := add_pos_of_pos_of_nonneg base_pos (moveCost_nonneg p)

lemma cut_le (D : Energy μ) (u : ‖P‖ = 1) (p : 0 ≤ T) :
    ‖cut D P T‖ ≤ moveCost T ∧ ‖flip D (cut D P T)‖ ≤ moveCost T := by
  have h := Rows.cut_norm D u p (show |(0:ℝ)| ≤ 2 by norm_num) 0
  have v := Rows.cut_norm D u p (show |(1/2:ℝ)| ≤ 2 by norm_num) 0
  rw [Regularization.move,Trim.origin,Energy.slide,neg_zero,Energy.power_zero,
    one_mul,mul_one] at h
  rw [Regularization.move,Trim.origin] at v
  rw [flip,l2_opNorm_conjTranspose]
  exact ⟨h,v⟩

lemma seed_le (B : Bins r δ) (D : Energy μ) (u : ‖P‖ = 1) (v : P.IsHermitian) (p : 0 ≤ T)
    (o : Option ↥B.points) :
    ‖seed B D P T o‖ ≤ bound T ∧ ‖flip D (seed B D P T o)‖ ≤ bound T := by
  cases o with
  | none =>
    have q : moveCost T ≤ bound T := le_add_of_nonneg_left base_pos.le
    exact (cut_le D u p).imp (fun h => h.trans q) (fun h => h.trans q)
  | some x =>
    have q : base ≤ bound T := le_add_of_nonneg_right (moveCost_nonneg p)
    exact (packet_le B D u v x.val).imp (fun h => h.trans q) (fun h => h.trans q)

lemma list_le (B : Bins r δ) (p : 0 ≤ T) (H : Sample d) (i : ↥H.sites × Index B) :
    ‖list B T H i‖ ≤ bound T := by
  have h := seed_le B H.energy (onsite_norm _ (i.1,i.2.1)) (onsite_hermitian _ _) p i.2.2.2
  simp only [list,atSite]
  split
  · exact h.2
  exact h.1

lemma right_le (B : Bins r δ) (p : 0 ≤ T) (H : Sample d) (i : ↥H.sites × Index B) :
    ‖right B T H i‖ ≤ bound T := by
  rcases i with ⟨z,j,b,o⟩
  rw [←l2_opNorm_conjTranspose,reverse]
  exact list_le B p H _

end Gibbs.FilteredList
