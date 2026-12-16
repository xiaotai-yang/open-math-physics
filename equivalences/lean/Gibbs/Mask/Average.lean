import Gibbs.Mask.Inversion

/-! # Bernoulli averaging of the corrected subset weights -/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [AddCommGroup E] [Module ℝ E]

def pay (r : ℝ) (f : Finset α → E) (A : Finset α) := (r ^ A.card) • f A

lemma combine (r : ℝ) (f : Finset α → E) (i : x ∉ S) :
    Z (pay r f) (insert x S) =
      Z (pay r f) S + r • Z (pay r (fun T => f (insert x T))) S := by
  rw [Z,sum_powerset_insert i,Z,Z,smul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun T j => ?_)
  rw [pay,pay,smul_smul,card_insert_of_notMem (fun h => i (mem_powerset.mp j h)),pow_succ']

lemma pay_insert (f : Finset α → E) (r : ℝ) (i : x ∉ S) :
    Z (pay r (Z f)) (insert x S) =
    (1+r) • Z (pay r (Z f)) S + r • Z (pay r (Z (fun V => f (insert x V)))) S := by
  rw [combine _ _ i,add_smul,one_smul,add_assoc,← smul_add]
  refine congrArg (_ + ·) (congrArg (r • ·) ?_)
  simp only [Z,pay,← sum_add_distrib]
  refine sum_congr rfl fun T j => ?_
  rw [sum_powerset_insert (fun h => i (mem_powerset.mp j h)),smul_add]

lemma average (f : Finset α → E) {p q : ℝ} (v : p * q = 1+p) (S : Finset α) :
    Z (pay p (Z (pay q f))) S = ((1+p) ^ S.card) • Z f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [pay]
  | insert x S h ih =>
    have e : Z (pay p (Z fun V => pay q f (insert x V))) S =
        q • Z (pay p (Z (pay q (fun V => f (insert x V))))) S := by
      rw [Z,Z,smul_sum]
      refine sum_congr rfl fun T t => ?_
      rw [pay,pay,smul_comm q,Z,Z]
      congr 1
      rw [smul_sum]
      refine sum_congr rfl fun V j => ?_
      rw [pay,pay,card_insert_of_notMem (fun i => h (mem_powerset.mp t (mem_powerset.mp j i))),
        smul_smul,pow_succ']
    rw [pay_insert _ _ h,e,ih,ih,smul_smul p,v,← smul_add,← smul_add,smul_smul,
      card_insert_of_notMem h,← pow_succ']
    rw [Z,Z,Z,sum_powerset_insert h]

def correction (r : ℝ) : ℝ := (1+r)/r

def corrected (r : ℝ) (f : Finset α → E) := Z (pay (correction r) (part f))

lemma integrate {r : ℝ} (p : 0 < r) (f : Finset α → E) (S : Finset α) :
    Z (pay r (corrected r f)) S = ((1+r)^S.card) • f S := by
  have a : r * correction r = 1+r := by rw [correction,mul_div_cancel₀ _ p.ne']
  rw [corrected,average _ a,reconstruct]

@[simp] lemma corrected_empty (r : ℝ) (f : Finset α → E) : corrected r f ∅ = f ∅ := by
  simp [corrected,pay]


end Gibbs.Mask
