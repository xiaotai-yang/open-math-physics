import Gibbs.Idle.Drift
import Gibbs.Idle.Jump

/-! # Exact vanishing of the lifted generator off the tested site -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}

lemma gain (D : Energy μ) (P : Op μ)
    (h : ∀ u, Commute (Binning.row D P u) W) :
    (∫ u, (Binning.row D P u)ᴴ * W * Binning.row D P u) =
      (∫ u, (Binning.row D P u)ᴴ * Binning.row D P u) * W := by
  have t := ((Synthesis.frame D).residual P 1).1
  simp only [Matrix.mul_one] at t
  simp_rw [Matrix.mul_assoc,fun u => (h u).symm.eq,←Matrix.mul_assoc]
  exact (LinearMap.mulRight ℂ W).toContinuousLinearMap.integral_comp_comm t

lemma separate (h : Free K z) (l : y.val ≠ z.val) (j : Axis) :
    Synthesis.lifted K.energy (onsite K.sites (y,j)) (test z) = 0 := by
  have t := (projection h).herm.eq
  have b := (drift_off h l j).eq
  have k := congrArg Matrix.conjTranspose b
  rw [conjTranspose_mul,conjTranspose_mul,t] at k
  rw [Synthesis.formula,gain _ _ (jump_off h l j),←Synthesis.gram _ (onsite_hermitian _ _),
    Matrix.add_mul,k]
  abel


end Gibbs.Idle
