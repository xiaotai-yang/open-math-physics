import JointAreaLaws.Merge.Mass

/-! A single site needs one update, since every nonempty flag is charged to that site. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Walk
variable {I A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Code.Format B]
    {X : I → Type} {C : Code.Context I} {L : ℕ} {S : Board C L A X B}
    {i : I} {m : ℕ} {W : S.Requests}

theorem only [Unique I] [Fintype I] [DecidableEq I] (i : I) :
    (Flags.marked i)ᶜ = {∅} := by
  ext F
  simp only [mem_compl,Flags.marked,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro h;exact eq_empty_of_forall_notMem fun j => (Subsingleton.elim j i).symm ▸ h
  rintro rfl;simp

theorem one_mass (f : Flags.Weights (Fin 1)) :
    Flags.mass f = (∑ F ∈ Flags.marked 0,f F) + f ∅ := by
  have h := sum_add_sum_compl (Flags.marked (0:Fin 1)) f
  rw [only,sum_singleton] at h;exact h.symm

theorem energy_base (R : S.Interval i m) {v : S.State i m} (hv : R.calibrated v) :
    Flags.mass (R.measure v) ≤ 2*R.measure v ∅ := by
  have hn := Conditioning.weight_nn R.grouped.line (S.fields v) (S.a i).weight ∅
  exact hv.2.trans (mul_le_mul_of_nonneg_right (by linarith [(S.a i).tolerance_small]) hn)

theorem singleton (R : S.Interval i 1) (h : S.Reader W)
    {v : S.State i 1} (hv : S.good v) :
    R.calibrated (R.pass h v) := by
  have he : R.pass h v = R.update h v 0 := by
    rw [← R.stage_end]
    exact R.stage_succ h v (0:Fin 1)
  rw [he]
  have ht := (R.rule h).reset v hv 0
  have hc := ht.cost
  rw [only,sum_singleton,← ht.keep ∅ (by simp)] at hc
  have hn : Board.Interval.slack S i ≤ (S.a i).tolerance := by
    have hm := (S.ha i).penalty (S.cold i) R.limit
    rw [Nat.cast_one,one_mul] at hm
    exact hm.trans (by have ht : 0 < (S.a i).tolerance := exp_pos _;linarith)
  refine ⟨(R.rule h).safe _ hv _,?_⟩
  rw [one_mass,add_mul,one_mul,add_comm (R.measure _ ∅)]
  exact add_le_add (hc.trans (mul_le_mul_of_nonneg_right hn (ht.after _))) le_rfl


end JointAreaLaws.Merge
