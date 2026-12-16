import Gibbs.Rotation.ColumnEstimate

/-! # Positivity converts a small off-diagonal block into a quadratic estimate -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

open Contraction
lemma corner_norm (p : Projection P) (e : Effect A) :
    ‖P * A * (1-P)‖ ≤ sqrt ‖P*A*P‖ := by
  have v : ‖P*A‖^2 ≤ ‖P*A*P‖ := by
    have a := (smaller_square e).conjTranspose_mul_mul_same P
    rw [p.herm.eq,Matrix.mul_sub,Matrix.sub_mul] at a
    have t := posSemidef_conjTranspose_mul_self (P*A)ᴴ
    apply le_trans _ (psd_norm_mono t ?_)
    · rw [l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose,sq]
    · rw [conjTranspose_conjTranspose,conjTranspose_mul,e.1.isHermitian.eq,p.herm.eq,
        ← Matrix.mul_assoc,Matrix.mul_assoc P A A]
      exact a
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) p.other.bound).trans
    (le_sqrt_of_sq_le v))

lemma pure_value {f : Op ι →⋆ₐ[ℂ] Op μ} {σ : State ι} (w : Alignment.Pure σ)
    (e : Within (ω.onAlgebra f) σ 0) (X : Op ι) :
    f σ.mat * f X * f σ.mat = ω.mean (f X) • f σ.mat := by
  rw [← map_mul,← map_mul,w.collapse,map_smul,← same_tests e X,State.onAlgebra_mean]

lemma expand_effect (p : Projection P) (e : Effect A) (ρ : State μ) :
    wt ρ (P*A*P) ≤ wt ρ A + 2 * ‖ρ.mean (P*A*(1-P))‖ := by
  have a := weight_pos ρ p.other.herm e.1
  have y := Complex.abs_re_le_norm (ρ.mean (P*A*(1-P)))
  have t := neg_le_abs ((ρ.mean (P*A*(1-P))).re)
  simp only [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,State.mean_diff,
    Complex.sub_re,both_ways ρ p.herm e.1.isHermitian] at a
  have r : (ρ.mean (P*A*(1-P))).re = (ρ.mean (P*A)).re - (ρ.mean (P*A*P)).re := by
    rw [Matrix.mul_sub,mul_one,State.mean_diff,Complex.sub_re]
  rw [r] at t y
  unfold wt
  linarith

lemma effect_bound (p : Projection P) (e : Effect A)
    (u : P*A*P = ω.mean A • P)
    (b : wt ρ (1-P) ≤ 1/2) (j : wt ρ A ≤ ε)
    (k : ‖ρ.mean (P*A*(1-P))‖ ≤ η * ‖P*A*(1-P)‖) (x : 0 ≤ η) :
    wt ω A ≤ 4*ε + 16*η^2 := by
  obtain ⟨g,y⟩ := Complex.nonneg_iff.mp (ω.mean_nonneg e.1)
  have m : ‖ω.mean A‖ = (ω.mean A).re := by
    exact (Complex.re_eq_norm.mpr (ω.mean_nonneg e.1)).symm
  have v := corner_norm p e
  rw [u,norm_smul,m] at v
  have q := k.trans (mul_le_mul_of_nonneg_left (v.trans
    (sqrt_le_sqrt (mul_le_of_le_one_right g p.bound))) x)
  have a := expand_effect p e ρ
  rw [wt,u,State.mean_smul,Complex.mul_re,← y,zero_mul,sub_zero] at a
  rw [wt,State.mean_diff,Complex.sub_re,State.mean_one,Complex.one_re] at b
  unfold wt at a j ⊢
  nlinarith [sq_nonneg (sqrt (ω.mean A).re - 4 * η),Real.sq_sqrt g,
    mul_le_mul_of_nonneg_left b g]

end Rotation
end Gibbs
