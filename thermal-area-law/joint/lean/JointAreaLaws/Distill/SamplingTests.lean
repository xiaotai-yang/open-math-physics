import JointAreaLaws.Distill.Survive

/-! Test each candidate with probability q in each of two bases.
Nonsinglet Bell labels fail in at least one of the two bases. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I : Type} [Fintype I] [DecidableEq I]

def pickProb (q : ℝ) (r : Option Bool) := if r=none then 1-2*q else q

theorem pick_total (q : ℝ) : ∑ r,pickProb q r = 1 := by
  rw [show (univ : Finset (Option Bool)) = {none,some false,some true} by decide]
  simp [pickProb];ring

theorem pick_nn {q : ℝ} (hq : 0 ≤ q) (hu : 2*q ≤ 1) (r : Option Bool) : 0 ≤ pickProb q r := by
  unfold pickProb;split <;> linarith

theorem average_cost (q : ℝ) :
    ∑ a : Pattern I,iid (pickProb q) a * (tested a).card = Fintype.card I * (2*q) := by
  let f (r : Option Bool) : ℝ := if r ≠ none then 1 else 0
  have h (a : Pattern I) : ((tested a).card:ℝ) = ∑ i,f (a i) := by
    rw [tested,← sum_boole]
  have hf : ∑ r,pickProb q r*f r = 2*q := by
    rw [show (univ : Finset (Option Bool)) = {none,some false,some true} by decide]
    simp [pickProb,f];ring
  simp_rw [h]
  rw [iid_mean _ f (pick_total q),hf]

def result (e : Label I) (i : I) (r : Option Bool) : Prop :=
  r ≠ none → value (r.getD false) e i = 1
instance (e : Label I) (i : I) : DecidablePred (result e i) := by
  unfold result;infer_instance

theorem accept_iff (S : Finset I) (a : Pattern I) (e : Label I) :
    accepts S a (results a e) ↔ ∀ i,i ∈ S → result e i (a i) := by
  have h (i : I) (hi : a i ≠ none) : results a e i = value ((a i).getD false) e i := by
    simp [results,record,basis,tested,hi]
  exact ⟨fun he i hi ht => (h _ ht).symm.trans (he i hi ht),
    fun he i hi ht => (h _ ht).trans (he i hi ht)⟩

def pass (q : ℝ) (S : Finset I) (e : Label I) :=
  ∑ a : Pattern I,if accepts S a (results a e) then iid (pickProb q) a else 0

def chance (q : ℝ) (e : Label I) (i : I) :=
  ∑ r,if result e i r then pickProb q r else 0

theorem pass_factor (q : ℝ) (S : Finset I) (e : Label I) :
    pass q S e = ∏ i ∈ S,chance q e i := by
  let f (i : I) (r : Option Bool) := if i ∈ S → result e i r then pickProb q r else 0
  have h (a : Pattern I) : (if accepts S a (results a e) then iid (pickProb q) a else 0) =
      ∏ i, f i (a i) := by
    split
    · rename_i h
      exact prod_congr rfl fun i _ => (if_pos ((accept_iff _ _ _).mp h i)).symm
    rename_i h
    rw [accept_iff] at h
    push Not at h
    obtain ⟨i,hi,hf⟩ := h
    exact (prod_eq_zero (mem_univ i) (show f i (a i) = 0 from if_neg (fun he => hf (he hi)))).symm
  have hf (i) : (∑ r,f i r) = if i ∈ S then chance q e i else 1 := by
    by_cases hi : i ∈ S <;> simp [f,hi,chance,pickProb]
  unfold pass
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ => Option Bool) f]
  simp_rw [hf]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype I] [DecidableEq I] in
theorem chance_bounds {q : ℝ} (hq : 0 ≤ q) (e : Label I) (i : I) :
    (if clean e i then 1 else 1-2*q) ≤ chance q e i ∧
      chance q e i ≤ (if clean e i then 1 else 1-q) := by
  rw [chance,show (univ : Finset (Option Bool)) = {none,some false,some true} by decide]
  rcases binary (e.1 i) with a|a <;> rcases binary (e.2 i) with b|b <;>
    constructor <;> simp [result,clean,value,pickProb,a,b] <;> linarith

theorem pass_bounds {q : ℝ} (hq : 0 ≤ q) (hu : 2*q ≤ 1) (S : Finset I) (e : Label I) :
    (1-2*q)^(mistakes S e) ≤ pass q S e ∧ pass q S e ≤ (1-q)^(mistakes S e) := by
  have h (r : ℝ) : r^(mistakes S e) = ∏ i ∈ S,if clean e i then 1 else r := by
    rw [mistakes,← prod_const,prod_filter];simp only [ite_not]
  have hl (i : I) : 0 ≤ (if clean e i then (1:ℝ) else 1-2*q) := by split <;> linarith
  rw [h,pass_factor,h]
  exact ⟨prod_le_prod (fun i _ => hl i) (fun i _ => (chance_bounds hq e i).1),
    prod_le_prod (fun i _ => (hl i).trans (chance_bounds hq e i).1)
      (fun i _ => (chance_bounds hq e i).2)⟩

end Screen
end JointAreaLaws.Distill
