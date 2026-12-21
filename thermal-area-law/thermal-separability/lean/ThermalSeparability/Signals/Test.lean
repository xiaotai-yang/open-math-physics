import ThermalSeparability.Signals.Cross
import ThermalSeparability.Analysis.Blur

/-! The scalar crossed test is entire and bounded. On the two
boundaries its exact bounds are the corresponding operator norms. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

variable {M : Op (I × J)}

omit [DecidableEq I] [DecidableEq J] in
theorem test_diff (hp : ρ.Faithful) (L : I → Op X) (R : J → Op X) (M : Op (I × J)) :
    Differentiable ℂ (test ρ L R M) := by
  have d : Differentiable ℂ (cp ρ) := fun _ => (cp_deriv hp _).differentiableAt
  have c : Entire (crossed ρ L R) := by
    intro p q
    let Z := fun z => L p.1 * rel ρ z R p.2 * ρ.mat * (L q.1)ᴴ * rel ρ z (reverse R) q.2
    have k : Differentiable ℂ Z := by unfold Z rel;fun_prop
    exact (entry_diff k).trace
  exact ((Entire.const M).mul c).trace

omit [DecidableEq I] [DecidableEq J] in
theorem test_uniform (ρ : State X) (L : I → Op X) (R : J → Op X) (M : Op (I × J)) :
    Analysis.Uniform (test ρ L R M) := by
  let K := ‖cp ρ (-1)‖
  let B := fun i j : I×J => (Fintype.card X:ℝ) *
    (‖L i.1‖ * (‖R i.2‖*K) * ‖ρ.mat‖ * ‖(L j.1)ᴴ‖ * (‖(reverse R) j.2‖*K))
  refine ⟨∑ p, ∑ q, ‖M p q‖ * B q p,by unfold B K;positivity,?_⟩
  intro z hl hr
  have b (R : J → Op X) (i : J) : ‖rel ρ z R i‖ ≤ ‖R i‖*K := by
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball ρ hl).op hl)))
      (cp_neg_bound _ hr) (norm_nonneg _) (norm_nonneg _))
  unfold test
  rw [trace_pair]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p _ => (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [norm_mul,crossed,of_apply]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (trace_op _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hK : 0 ≤ K := norm_nonneg _
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ (b (reverse R) p.2) (norm_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hK)) (norm_nonneg _))
      (norm_nonneg _))
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (b R q.2) (norm_nonneg _))

theorem test_left (hp : ρ.Faithful) (hl : Iso L) (hr : Iso R) (hm : ‖M‖ ≤ 1) (t : ℝ) :
    ‖test ρ L R M (axis t)‖ ≤ 1 :=
  (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_one₀ hm (trNorm_nonneg _) (crossed_norm hp hl hr _))

theorem test_right (hp : ρ.Faithful) (hl : Iso L) (hr : Stationary ρ R)
    (M : Op (I × J)) (t : ℝ) : ‖test ρ L R M (edge t)‖ ≤ ‖ptRight M‖ := by
  have e : test ρ L R M (edge t) =
      trace (ptRight M * ptRight (crossed ρ L R (edge t))) := by
    rw [pt_trace,ptRight_twice];rfl
  rw [e]
  exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (crossed_pt hp hl hr _))

theorem compare_cross (hp : ρ.Faithful) (hl : Iso L) (hr : Iso R)
    (hm : HermTest M) (t : ℝ) :
    ‖test ρ L R M (axis t) - (labelState ρ (hl.lr (hr.forward hp t))).mean M‖ ≤
      size ρ (rl L (forward ρ t R) - lr L (forward ρ t R)) := by
  let F := lr L (forward ρ t R)
  let G := rl L (forward ρ t R)
  rw [test,crossed_axis,State.mean,label_mat,record,gram,trace_mul_comm _ M,
    ←trace_sub,←Matrix.mul_sub,←Matrix.mul_sub,←conjTranspose_sub]
  apply (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
  apply (mul_le_of_le_one_left (trNorm_nonneg _) hm.2).trans
  apply (tr_cross _ _).trans
  rw [packet_dist,packet_hs,(hl.lr (hr.forward hp t)).size_eq,one_mul]

end ThermalSeparability.Columns
