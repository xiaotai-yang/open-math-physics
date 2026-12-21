import JointAreaLaws.Flags.Sweep

/-! After a join, a fixed number of complete scans reduces the removal weight to any prescribed tolerance. -/
noncomputable section
namespace JointAreaLaws.Flags
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] {p ε B : ℝ}
    {f : X → Weights I} {good : X → Prop} {step : X → I → X}
    {L : List I} {x : X}

omit [Fintype I] [DecidableEq I] in
theorem round_budget (hp : 0 ≤ p) (he : ε ≤ 1)
    (hl : L.length * p ≤ ε/8) : (1+p)^L.length-1 ≤ ε/4 := by
  have hu : (1+p)^L.length ≤ exp (L.length*p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];apply add_one_le_exp) _
  linarith [hu.trans (Process.small_exp (by positivity) (by linarith))]

variable (h : Rule f good step p)

include h

theorem Rule.contract (hl : ∀ i,i ∈ L) (hx : good x) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ht : L.length * p ≤ ε/8) (k : ℕ) :
    let y := (L.foldl step)^[k] x
    good y ∧ f y ∅ = f x ∅ ∧
      mass (f y) ≤ (1+ε/2)*f x ∅ + exp (-(k:ℝ)/2)*mass (f x) := by
  have hz := h.pos x hx ∅
  have hm : 0 ≤ mass (f x) := sum_nonneg (fun F _ => h.pos _ hx F)
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,neg_zero,zero_div,exp_zero,one_mul]
    exact ⟨hx,trivial,le_add_of_nonneg_left (by positivity)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ha,hb,hc⟩ := ih
    obtain ⟨hg,hh,hs⟩ := h.sweep L hl ha
    rw [hb] at hs
    refine ⟨hg,hh.trans hb,hs.trans ?_⟩
    have hz' : 0 ≤ mass (f ((L.foldl step)^[k] x)) := sum_nonneg fun F _ => h.pos _ ha F
    have ht' : (ε/4)*(1+ε/2) ≤ ε/2 := by nlinarith
    have hv : ε/4 ≤ exp (-(1:ℝ)/2) := by linarith [add_one_le_exp (-(1:ℝ)/2)]
    refine (add_le_add le_rfl (mul_le_mul (round_budget h.nn he' ht) hc hz' (by positivity))).trans ?_
    rw [Nat.cast_succ,show -((k:ℝ)+1)/2 = -1/2 + -(k:ℝ)/2 by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_right ht' hz,
      mul_le_mul_of_nonneg_right hv (mul_nonneg (exp_pos (-(k:ℝ)/2)).le hm)]

theorem Rule.optimize (hl : ∀ i,i ∈ L) (hx : good x) (he : 0 < ε) (he' : ε ≤ 1)
    (ht : L.length * p ≤ ε/8) (hb : mass (f x) ≤ exp B * f x ∅)
    {k : ℕ} (hk : B-log (ε/2) ≤ k/2) :
    let y := (L.foldl step)^[k] x
    good y ∧ f y ∅ = f x ∅ ∧ mass (f y) ≤ (1+ε)*f x ∅ := by
  obtain ⟨ha,hr,hc⟩ := h.contract hl hx he.le he' ht k
  refine ⟨ha,hr,hc.trans ?_⟩
  have hv : exp (-(k:ℝ)/2)*mass (f x) ≤ (ε/2)*f x ∅ := by
    refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le (by positivity : 0 < ε/2)).mp
      (by linarith)) (h.pos _ hx _)
  linarith


end JointAreaLaws.Flags
