import Gibbs.Binning.Integral
import Gibbs.GramLine.Physical

/-! # A finite sum with genuine interval-supported right factors -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


lemma as_parts (D : Energy μ) (P : Op μ) (v : ℝ) :
    term B D P v = ∑ u ∈ B.points, part B D P u v := by
  rw [term,sample,conjTranspose_sum,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  unfold part
  by_cases h : v ∈ B.cell u
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,conjTranspose_zero,zero_mul,mul_zero]

lemma finite (D : Energy μ) (P : Op μ) : Integrable (term B D P) := by
  simp_rw [funext (as_parts B D P)]
  exact integrable_finset_sum _ fun u _ => part_int B D P u

lemma integral (D : Energy μ) (P : Op μ) :
    (∫ v, term B D P v) = gram B D P := by
  simp_rw [as_parts]
  rw [integral_finset_sum _ fun u _ => part_int B D P u]
  exact sum_congr rfl fun u _ => part_eval B D P u

theorem close (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (l : ‖P‖ ≤ 1) :
    ‖gram B D P - GramLine.jumpGram D P‖ ≤ ε * ∫ u, envelopeR r u := by
  rw [←integral]
  refine compare_integrals (idOp _) (finite B D P) (block_int _ _ 0)
    (envelopeR_int p) fun v => ?_
  change ‖(sample B D P v)ᴴ * row D P v - (row D P v)ᴴ * row D P v‖ ≤ _
  rw [←Matrix.sub_mul,←conjTranspose_sub]
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul (sample_close B a p h l v) (a.row_bound p h _ _)
    (norm_nonneg _) ((norm_nonneg _).trans (sample_close B a p h l v))

end Gibbs.Binning
