import Magnets.Twin.Site
import Magnets.Twin.Cost

/-! # Single-site swaps controlled by the exact sampler energy -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

lemma site_letter (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (inc : Incident Λ V J) (j : 0 ≤ J)
    (l : 4*|s| ≤ 1/2) (w : 1 ≤ x) (i : Λ) (M : Op (Bits Λ)) :
    Letter (H.pair H) s (M ⊗ₖ psi H) (sw Λ {i.val}) (rate 8 x)
      (exp (fee (Rows.width d R J)*x)*√(Rows.patch H Λ M)) := by
  let r := Rows.width d R J
  have p : 0 < r := Rows.width_pos d R j
  let t := bandRate r * x
  have q : 0 ≤ t := band_pos p w
  let P := fun a : Axis => onsite Λ (i,a)
  let F := fun a : Axis => Rows.cut H (P a) t ⊗ₖ P a
  let G := fun a : Axis => P a ⊗ₖ P a
  have e : sw Λ {i.val} = gate G := site_swap i
  have c (a) : ‖F a - G a‖ ≤ Rows.tailCost r * Rows.tail r t := by
    dsimp only [F,G]
    rw [←sub_tensor]
    refine (tensor_norm _ _).trans ?_
    rw [show ‖P a‖ = 1 from onsite_norm _ _,mul_one]
    exact Rows.cut_close p q (Rows.seed_decay h k inc j _)
  have b (a) : Wave.defect (H.pair H) s (M ⊗ₖ psi H) (F a) ≤
      factor * (√(Rows.patch H Λ M) * Rows.moveCost t) := by
    apply (pair_defect H H M _ (show ‖P a‖ ≤ 1 from (onsite_norm _ _).le) s).trans
    exact defect_cut q l (Rows.seed_le i.property a H M)
  rw [e]
  apply gate_letter F G (by rw [← e,sw_norm]) c b (band_error p w) (band_defect p w _)
  exact mul_nonneg factor_pos.le (mul_nonneg (sqrt_nonneg _) (Rows.moveCost_nonneg q))

end Magnets.Twin
