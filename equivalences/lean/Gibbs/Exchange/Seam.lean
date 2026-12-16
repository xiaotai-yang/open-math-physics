import Gibbs.Exchange.Pair

/-! # Only nonzero interactions meeting both sides can change -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g b)
variable {L : Interaction d} {B C : Finset (Region d)} {X : Region d}

open scoped Classical in
def seam (Λ : Region d) (L : Interaction d) (W : Region d) :=
  (supports Λ).filter fun X => L X ≠ 0 ∧ ¬ X ⊆ W ∧ ¬ Disjoint X W

lemma mem_seam :
    X ∈ seam Λ L W ↔ X ∈ supports Λ ∧ L X ≠ 0 ∧ ¬ X ⊆ W ∧ ¬ Disjoint X W :=
  mem_filter

lemma seam_sub : seam Λ L W ⊆ supports Λ := filter_subset _ _

lemma inactive (t : X ∈ supports Λ) (k : X ∉ seam Λ L W) :
    delta v L W X = 0 := by
  rw [delta_eq v L (mem_supports.mp t).2]
  by_cases a : L X = 0
  · simp [a,tandem]
  by_cases b : X ⊆ W
  · rw [unchanged b,sub_self,map_zero]
  have h := not_not.mp (fun c => k (mem_seam.mpr ⟨t,a,b,c⟩))
  rw [Patch.exchange_off h,sub_self,map_zero]

lemma delta_bound (L : Interaction d) (W X : Region d) :
    ‖delta v L W X‖ ≤ 4*‖L X‖ := by
  have h : ‖coupled (g:=g) (b:=b) L X‖ ≤ 2*‖L X‖ := by
    rw [coupled,two_mul]
    exact (norm_add_le _ _).trans (add_le_add ((embed_norm _ _).trans (term_bound Λ L X))
      ((embed_norm _ _).trans (term_bound Λ L X)))
  exact (norm_sub_le _ _).trans (by linarith [(embed_norm (transform v W) _).trans h])

lemma residual_cost (t : Incident Λ L J) (i : I ⊆ Λ) (m : B ⊆ seam Λ L W)
    (k : ∀ X ∈ B, ¬Disjoint X I) :
    ‖∑ X ∈ B, delta v L W X‖ ≤ 4*(J*I.card) := by
  have y := t.budget i B (m.trans seam_sub) k
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => delta_bound v L W x).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left y (by norm_num)

end Gibbs.Exchange
