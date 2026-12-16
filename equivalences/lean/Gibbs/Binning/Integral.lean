import Gibbs.Binning.Sample

/-! # Matrix-valued integrals of accepted rows over bounded cells -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


lemma amplitude_int (ν : ℝ) : Integrable (fun u => amplitude u ν) := by
  have hg : Continuous (fun u => amplitude u ν) := by unfold amplitude;fun_prop
  apply (bare_finite ν).mono' hg.aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_of_nonneg (amplitude_pos _ _).le,accepted]
  exact mul_le_of_le_one_left (bare_pos _ _).le (accept_le _)

lemma row_int (D : Energy μ) (P : Op μ) : Integrable (row D P) :=
  integrable_finset_sum _ fun i _ =>
    (((amplitude_int (D.freq i)).ofReal).mul_const (phase (D.freq i) 0)).smul_const _

def packet (D : Energy μ) (P : Op μ) (u : ℝ) := ∫ v in B.cell u, row D P v

def term (D : Energy μ) (P : Op μ) (v : ℝ) := (sample B D P v)ᴴ * row D P v

def gram (D : Energy μ) (P : Op μ) :=
  ∑ u ∈ B.points, (row D P u)ᴴ * packet B D P u

def part (D : Energy μ) (P : Op μ) (u v : ℝ) :=
  (row D P u)ᴴ * (B.cell u).indicator (row D P) v

lemma part_int (D : Energy μ) (P : Op μ) (u : ℝ) : Integrable (part B D P u) :=
  ((row_int D P).indicator (B.measurable u)).const_mul _

lemma part_eval (D : Energy μ) (P : Op μ) (u : ℝ) :
    (∫ v, part B D P u v) = (row D P u)ᴴ * packet B D P u := by
  unfold part packet
  rw [←integral_indicator (B.measurable u)]
  exact (LinearMap.mulLeft ℂ (row D P u)ᴴ).toContinuousLinearMap.integral_comp_comm
    ((row_int D P).indicator (B.measurable u))

end Gibbs.Binning
