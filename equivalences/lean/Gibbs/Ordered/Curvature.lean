import Gibbs.Ordered.Taylor
import Gibbs.Conditioning.Sech

/-! # The two Taylor remainders use different norms -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

def asVector : Op μ →L[ℝ] E (μ × μ) :=
  LinearMap.toContinuousLinearMap {
    toFun := flat
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma ham_brack (b : ℝ) (H A : Op μ) : ham b H A = ((b:ℂ)*Complex.I) • brack H A := rfl

lemma physical_error (D : Energy μ) (U : Op μ) {r : Op μ} (h : matHsNorm r = 1)
    (ht : 0 ≤ t) :
    matHsNorm ((D.rotate t U-U-(t:ℂ) • ham 1 D.mat U)*r) ≤
      ‖brack D.mat (brack D.mat U)‖*t^2 := by
  apply (hs_op h).trans
  refine path_error (ham 1 D.mat) (ContinuousLinearMap.id ℝ (Op μ)) U ?_ ht
  intro s
  apply (D.flow_norm _ _ _).trans
  simp only [ham_brack,map_smul,norm_smul,Complex.ofReal_one,one_mul,Complex.norm_I]
  simp

lemma modular_error (X : Energy μ) (A : Op μ) (ht : 0 ≤ t) :
    matHsNorm (X.rotate (-t) A-A-(t:ℂ) • ham (-1) X.mat A) ≤
      matHsNorm (brack X.mat (brack X.mat A))*t^2 := by
  have h (s : ℝ) (U : Op μ) : flow (ham (-1) X.mat) s U = X.rotate (-s) U := by
    rw [X.flow_eq_rotate,mul_neg_one]
  rw [←h,←flat_norm]
  refine path_error (ham (-1) X.mat) asVector A ?_ ht
  intro s
  change ‖flat _‖ ≤ _
  rw [flat_norm,h,hs_rotate]
  simp only [ham_brack,map_smul,hs_smul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,
    one_mul,norm_neg,Complex.norm_I]
  simp

end Ordered
end Gibbs
