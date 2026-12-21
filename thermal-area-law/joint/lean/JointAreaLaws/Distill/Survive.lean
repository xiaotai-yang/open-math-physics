import JointAreaLaws.Distill.Learn
import JointAreaLaws.Distill.Decoder

/-! Keep the untested positions of each copy that passes all its
singlet tests. Failing copies are ignored, never postselected. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def accepts (S : Finset I) (a : Pattern I) (u : Str I) := ∀ i ∈ S,a i ≠ none → u i = 1
instance (S : Finset I) (a : Pattern I) (u : Str I) : Decidable (accepts S a u) := by
  unfold accepts;infer_instance
def selected (S : Finset I) (a : Pattern I) (u : Str I) :=
  if accepts S a u then S.filter (fun i => a i=none) else ∅
def survive (S : Finset I) (a : Pattern I) (e : Label I) := selected S a (results a e)
def score (S : Finset I) (a : Pattern I) (e : Label I) : ℝ :=
  (survive S a e).card - 8192 * (mistakes (survive S a e) e:ℝ)

def allTests (L : Type) (a : Pattern I) : Pattern (L × I) := fun p => a p.2

theorem result_pack (a : Pattern I) (e : L → Label I) (l : L) :
    (flat L I).symm (results (allTests L a) (pack L I e)) l = results a (e l) := by
  funext i
  change results _ _ (l,i) = _
  simp only [results,record,tested,mem_filter,mem_univ,true_and,allTests,basis,value,ite_apply]
  rfl

def pick (S : L → Finset I) (a : Pattern I) (u : Str (L × I)) :=
  flags fun l => selected (S l) a ((flat L I).symm u l)

omit [DecidableEq L] in
theorem pick_ok (S : L → Finset I) (a : Pattern I) (u) (i) (hi : i ∈ pick S a u) :
    allTests L a i = none := by
  have h := (mem_filter.mp hi).2
  dsimp only [selected] at h
  split at h
  · exact (mem_filter.mp h).2
  exact (notMem_empty _ h).elim

theorem pick_eq (S : L → Finset I) (a : Pattern I) (e : L → Label I) :
    pick S a (results (allTests L a) (pack L I e)) =
      flags (fun l => survive (S l) a (e l)) := by
  simp only [pick,survive,result_pack]

theorem score_total (S : L → Finset I) (a : Pattern I) (e : L → Label I) :
    let K := pick S a (results (allTests L a) (pack L I e))
    (K.card:ℝ) - 8192 * (mistakes K (pack L I e):ℝ) =
      ∑ l,score (S l) a (e l) := by
  simp only [pick_eq,score,flags_card,mistakes_pack,Nat.cast_sum,sum_sub_distrib,mul_sum]

theorem enough (S : L → Finset I) (a : Pattern I) (e : L → Label I)
    (h : (Fintype.card L:ℝ)*(Fintype.card I/64:ℝ) ≤ ∑ l,score (S l) a (e l)) :
    good (pick S a (results (allTests L a) (pack L I e)))
      (Fintype.card L * Fintype.card I / 8192) (pack L I e) := by
  let K := pick S a (results (allTests L a) (pack L I e))
  have hi : (Fintype.card L:ℝ)*(Fintype.card I/64:ℝ) ≤
      (K.card:ℝ) - 8192 * (mistakes K (pack L I e):ℝ) :=
    h.trans_eq (score_total S a e).symm
  have hx : Fintype.card L * Fintype.card I ≤ 64 * K.card := by
    exact_mod_cast (show (Fintype.card L:ℝ)*Fintype.card I ≤ 64 * K.card by
      linarith [show (0:ℝ) ≤ mistakes K (pack L I e) by positivity])
  have hy : 8192 * mistakes K (pack L I e) ≤ K.card := by
    exact_mod_cast (show 8192 * (mistakes K (pack L I e):ℝ) ≤ K.card by
      linarith [show (0:ℝ) ≤ Fintype.card L*(Fintype.card I/64:ℝ) by positivity])
  have hh := card_le_univ K
  rw [Fintype.card_prod] at hh
  change good K _ _
  unfold good;omega

theorem block_protocol (S : L → Finset I) (a : Pattern I)
    (ht : 0 < Fintype.card L * Fintype.card I / 8192) :
    Corrects (Str (Fin (32*(Fintype.card L * Fintype.card I / 8192))))
      (fun e : Label (L × I) => (Fintype.card L:ℝ)*(Fintype.card I/64:ℝ) ≤
        ∑ l,score (S l) a ((pack L I).symm e l)) := by
  apply (adaptive_pool (allTests L a) (pick S a) (pick_ok S a) ht).mono
  intro e
  obtain ⟨e,rfl⟩ := (pack L I).surjective e
  rw [Equiv.symm_apply_apply]
  exact enough S a e

end Screen
end JointAreaLaws.Distill
