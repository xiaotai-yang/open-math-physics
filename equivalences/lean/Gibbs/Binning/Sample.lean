import Gibbs.Binning.Select

/-! # A bounded point sample controls one side of the Gram integral -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


def sample (D : Energy μ) (P : Op μ) (v : ℝ) :=
  ∑ u ∈ B.points, (B.cell u).indicator (fun _ => row D P u) v

lemma sample_eq (D : Energy μ) (P : Op μ) (m : u ∈ B.points) (k : v ∈ B.cell u) :
    sample B D P v = row D P u := by
  rw [sample,sum_eq_single_of_mem u m,Set.indicator_of_mem k]
  exact fun w g t => Set.indicator_of_notMem (fun l => t (B.unique g m l k)) _

lemma sample_zero (D : Energy μ) (P : Op μ) (w : ∀ u ∈ B.points, v ∉ B.cell u) :
    sample B D P v = 0 := sum_eq_zero (fun u m => Set.indicator_of_notMem (w u m) _)

lemma sample_le (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (v : ℝ) :
    ‖sample B D P v‖ ≤ 2 * envelopeR r v := by
  by_cases u : ∃ u ∈ B.points, v ∈ B.cell u
  · obtain ⟨u,i,k⟩ := u
    rw [sample_eq B D P i k]
    exact (a.row_bound p h 0 u).trans (B.control k)
  push Not at u
  rw [sample_zero B D P u,norm_zero]
  exact mul_nonneg zero_le_two (envelopeR_nonneg _ _)

lemma sample_close (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (l : ‖P‖ ≤ 1)
    (v : ℝ) : ‖sample B D P v - row D P v‖ ≤ ε := by
  by_cases u : ∃ u ∈ B.points, v ∈ B.cell u
  · obtain ⟨u,i,k⟩ := u
    rw [sample_eq B D P i k]
    exact (row_close D h l u v).trans (B.small k)
  push Not at u
  rw [sample_zero B D P u,zero_sub,norm_neg]
  exact (a.row_bound p h 0 v).trans (B.outside v u)

end Gibbs.Binning
