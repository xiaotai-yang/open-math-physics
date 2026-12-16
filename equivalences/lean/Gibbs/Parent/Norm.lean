import Gibbs.Parent.Time

/-! # A uniform bound on the norm of each doubled seed -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

lemma piece_zero (D : Energy μ) (i : μ × μ) : D.piece i 0 = 0 := by
  simp [Energy.piece,Energy.fromBasis,Energy.toBasis]

lemma seed_zero (D : Energy μ) : seed D 0 = 0 := by
  simp [seed,matrix_eq,channel,difference,piece_zero]

theorem seed_bound (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (k : ‖P‖ ≤ 1) :
    ‖seed D P‖ ≤ comparisonCost r := by
  have w : Decay D 0 r := by
    intro u
    simpa only [band,piece_zero,smul_zero,sum_const_zero,norm_zero] using
      (show 0 ≤ front r * exp (-r*|u|) from mul_nonneg (front_pos _).le (exp_nonneg _))
  have e : Orbit (idOp μ) D 0 D P 1 := by
    intro t
    rw [show D.rotate t 0 = 0 from map_zero (flow (ham 1 D.mat) t),map_zero,zero_sub,
      norm_neg,one_mul]
    exact (D.rotate_norm t _).trans (k.trans (Real.one_le_exp (abs_nonneg _)))
  have v : Pair (idOp μ) D 0 D P r 1 :=
    ⟨fun _ => rfl,isHermitian_zero,h,w,a,p,zero_le_one,e⟩
  simpa only [seed_zero,map_zero,zero_sub,norm_neg,mul_one] using v.comparison

end Parent
end Gibbs
