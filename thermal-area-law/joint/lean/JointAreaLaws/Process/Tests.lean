import JointAreaLaws.Process.Stack

/-! Multilinear substitution of history errors at any selected set of sites. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X Y : Type} [DecidableEq I] [AddCommGroup X] [Module ℂ X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {S : X → Prop}
    {a M t : ℝ} {s : Finset I} {e : I → X}

theorem mixed_bound (F : MultilinearMap ℂ (fun _ : I => X) ℂ) (ha : 0 ≤ a)
    (h : ∀ i ∈ s,Bound S (e i) a) (hM : 0 ≤ M)
    (g : ∀ y : I → X, (∀ i ∈ s,S (y i)) → (∀ i ∉ s,y i = e i) → ‖F y‖ ≤ M) :
    ‖F e‖ ≤ a^s.card*M := by
  induction s using Finset.induction_on generalizing e with
  | empty => simpa using g e (by simp) (by simp)
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    have he := h i (by simp) (F.toLinearMap e i) (a^s.card*M) (by positivity)
    rw [MultilinearMap.toLinearMap_apply,Function.update_eq_self] at he
    refine he fun w hw => ih (e := Function.update e i w) ?_ ?_
    · intro j hj
      rw [Function.update_of_ne (by rintro rfl;contradiction : j ≠ i)]
      exact h _ (by simp [hj])
    intro y hy hv
    apply g
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hv _ hi,Function.update_self];exact hw
      exact hy _ hj
    intro j hj
    simp only [mem_insert,not_or] at hj
    rw [hv _ hj.2,Function.update_of_ne hj.1]

def pairTest (L : Op Y) : Op Y →ₗ[ℂ] ℂ where
  toFun A := trace (L*A)
  map_add' A B := by rw [Matrix.mul_add,trace_add]
  map_smul' c A := by simp

theorem mixed_sx (F : MultilinearMap ℂ (fun _ : I => X) (Op Y)) (ha : 0 ≤ a)
    (ht : 0 < t) (ht' : t < 1) (h : ∀ i ∈ s,Bound S (e i) a) (hM : 0 ≤ M)
    (g : ∀ y : I → X, (∀ i ∈ s,S (y i)) → (∀ i ∉ s,y i = e i) → sx t (F y) ≤ M) :
    sx t (F e) ≤ a^s.card*M := by
  refine sx_test_bound ht ht' (by positivity) _ fun L hL =>
    mixed_bound ((pairTest L).compMultilinearMap F) ha h hM fun y hy hv => ?_
  exact (trace_pair_le ht.le ht'.le L (F y)).trans
    ((mul_le_of_le_one_left (sx_nonneg _ _) hL).trans (g y hy hv))

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] in
theorem map_difference (F : MultilinearMap ℂ (fun _ : I => X) (Op Y))
    (s : Finset I) (f g : I → X) :
    F (s.piecewise f g) - F g =
      ∑ r ∈ s.powerset.erase ∅, F (r.piecewise (f-g) g) := by
  have hu := F.map_piecewise_add (f-g) g s
  rw [sub_add_cancel,← add_sum_erase _ _ (show ∅ ∈ s.powerset by simp)] at hu
  simp only [piecewise_empty] at hu
  rw [hu,add_sub_cancel_left]


end JointAreaLaws.Process
