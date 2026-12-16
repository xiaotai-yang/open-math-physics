import Gibbs.DecaySpace.Interpolate

/-! # The gain is a single commutator after subtracting the unital part -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

open Synthesis

def change (D : Energy μ) (P : Op μ) (X : Op (μ × μ)) (u : ℝ) :=
  (Binning.row D P u)ᴴ * Lift.bracket X (Binning.row D P u)

lemma integral_change (D : Energy μ) (P : Op μ) (X : Op (μ × μ)) :
    Integrable (change D P X) ∧
    (∫ u, change D P X u) =
      (∫ u, (Binning.row D P u)ᴴ * X * Binning.row D P u) -
      (∫ u, (Binning.row D P u)ᴴ * Binning.row D P u) * X := by
  let F := fun u => (Binning.row D P u)ᴴ * Binning.row D P u
  let L := (LinearMap.mulRight ℂ X).toContinuousLinearMap
  have h : Integrable F := by
    simpa only [F,Matrix.mul_one] using ((Synthesis.frame D).residual P 1).1
  have k := ((Synthesis.frame D).residual P X).1
  have e : change D P X = (fun u =>
      (Binning.row D P u)ᴴ * X * Binning.row D P u) - fun u => L (F u) := by
    ext u : 1
    rw [Pi.sub_apply,change,Lift.bracket,Matrix.mul_sub,←Matrix.mul_assoc,←Matrix.mul_assoc]
    rfl
  rw [e]
  refine ⟨k.sub (L.integrable_comp h),?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub k (L.integrable_comp h),L.integral_comp_comm h]
  rfl

theorem action [Nonempty μ] (D : Energy μ) (h : P.IsHermitian) (X : Op (μ × μ)) :
    lifted D P X = (∫ u, change D P X u) - Lift.bracket X (driftOp D P)ᴴ := by
  rw [Synthesis.formula,(integral_change D P X).2,←Synthesis.gram D h,Lift.bracket]
  noncomm_ring


end Gibbs.DecaySpace
