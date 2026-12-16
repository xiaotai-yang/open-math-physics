import Gibbs.Mask.Radii
import Gibbs.Dilute.Positive

/-! # Positive quantum expansion at any prescribed mark density -/
noncomputable section
open Finset Gibbs.Dilute Real Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Mask
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : Type} [DecidableEq α] {S T A B : Finset α} {G : Graph α}
  {d R : ℕ} {loc : α → Site d} {p r : ℝ} {Y : Finset α → Op ι}

def Prepared (S : Finset α) (G : Graph α) (p : ℝ) (Y : Finset α → Op ι) :=
  corrected p Y ∅ = 1 ∧ Factors G S (corrected p Y) ∧
  (∀ U ⊆ S, ‖corrected p Y U‖ ≤ 2^U.card) ∧
  ((∀ U ⊆ S, (Y U).IsHermitian) → ∀ U ⊆ S, 0 ≤ corrected p Y U)

omit [Fintype ι] [DecidableEq ι] in
lemma herm_pay (h : ∀ U ⊆ S, (Y U).IsHermitian) (p : ℝ) (u : T ⊆ S) :
    (pay p (part Y) T).IsHermitian := by
  unfold pay part
  apply IsHermitian.smul _ (show IsSelfAdjoint (p^T.card) from star_trivial _)
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun V _ =>
    ((h _ (sdiff_subset.trans u)).smul (show IsSelfAdjoint ((-1:ℝ)^V.card) from star_trivial _)).eq

theorem within.prepare (h : within d R p r) (a : 0 < p) (s : Polymer.Sparse loc S)
    (k : Factors (Polymer.grid loc R) S Y) (e : Y ∅ = 1)
    (m : Major S (part Y) (fun _ => 4 * r * exp 1)) :
    Prepared S (Polymer.grid loc R) p Y := by
  have x := h.1
  have b : 0 ≤ correction p := by unfold correction; positivity
  refine ⟨(corrected_empty _ _).trans e,corrected_factors k p,
    fun _ i => corrected_bound a (by positivity) (h.small a) m i,?_⟩
  intro g U u
  have n := s.reserve R (mul_nonneg b (by positivity)) h.2.2
  apply (n.shrink u).positive ((pay_factors (part_factors k) _).shrink u)
    ((pay_major b m).shrink u) _ (fun W i => herm_pay g _ (i.trans u))
  simp only [pay,card_empty,pow_zero,one_smul,empty_part,e]
  exact (PosSemidef.one (n := ι) (R := ℂ)).nonneg


end Gibbs.Mask
