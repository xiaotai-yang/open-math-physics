import JointAreaLaws.Sharp.Cut
import JointAreaLaws.Simulation
import JointAreaLaws.DynamicalLaw

/-! Schatten stability for the product of two approximate quarter powers, including non-Hermitian insertions. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem sx_test_bound [Nonempty ι] {x a : ℝ} (hx : 0 < x) (hx' : x < 1)
    (ha : 0 ≤ a) (M : Op ι)
    (h : ∀ L : Op ι,sx (1-x) L ≤ 1 → ‖trace (L*M)‖ ≤ a) : sx x M ≤ a := by
  rw [sx_pos hx]
  refine test_bound _ ((one_lt_div hx).mpr hx') (q := 1/(1-x)) (by simp) ha ?_
  exact fun L => h _ (by rw [sx_pos (by linarith : 0 < 1-x)];exact L.property)

theorem sx_triangle [Nonempty ι] {x : ℝ} (hx : 0 < x) (hx' : x < 1) (M N : Op ι) :
    sx x (M+N) ≤ sx x M + sx x N := by
  refine sx_test_bound hx hx' (add_nonneg (sx_nonneg _ _) (sx_nonneg _ _)) _ fun L hL => ?_
  rw [Matrix.mul_add,trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((trace_pair_le hx.le hx'.le _ _).trans (mul_le_of_le_one_left (sx_nonneg _ _) hL))
    ((trace_pair_le hx.le hx'.le _ _).trans (mul_le_of_le_one_left (sx_nonneg _ _) hL)))

theorem sx_sum [Nonempty ι] {x : ℝ} (hx : 0 < x) (hx' : x < 1) {I : Type} (s : Finset I)
    (f : I → Op ι) : sx x (∑ i ∈ s,f i) ≤ ∑ i ∈ s,sx x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty,sx_pos hx]
    exact ((schattenNorm_eq_zero_iff (by positivity : 0 < 1/x) _).mpr rfl).le
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (sx_triangle hx hx' _ _).trans (add_le_add le_rfl ih)

theorem Cheap.sx_le [Nonempty ι] [Nonempty κ] {X : Op (ι × κ)} {x b : ℝ}
    (hx : 0 < x) (hx' : x < 1) (h : Cheap (1/x) X b) : sx x X ≤ b := by
  obtain ⟨_,⟨I,inst,L,R,rfl,rfl⟩,he⟩ := h
  apply (sx_sum hx hx' _ _).trans
  change (∑ i,sx x (matKron (L i) (R i))) ≤ _
  simp only [sx_kron_pos hx,sx_pos hx]
  exact he

theorem sx_half (M : Op ι) : sx (1/2) M = matHsNorm M := by
  rw [sx_pos (by norm_num : (0:ℝ) < 1/2),show 1/(1/2:ℝ) = 2 by norm_num,schattenNorm_two]

theorem quarter_pair (L M R : Op ι) (hM : ‖M‖ ≤ 1) :
    matHsNorm (L*M*R) ≤ sx (1/4) L * sx (1/4) R := by
  have hh : sx (1/4) (L*M) ≤ sx (1/4) L := by
    have he := sx_mul (by norm_num : (0:ℝ) ≤ 1/4) le_rfl (by norm_num) L M
    rw [add_zero,sx_zero] at he
    exact he.trans (mul_le_of_le_one_right (sx_nonneg _ _) hM)
  rw [← sx_half,show (1:ℝ)/2 = 1/4 + 1/4 by norm_num]
  exact (sx_mul (by norm_num) (by norm_num) (by norm_num) _ _).trans
    (mul_le_mul_of_nonneg_right hh (sx_nonneg _ _))

theorem quarter_error [Nonempty ι] {L M R U V : Op ι} {δ : ℝ} (hδ : δ ≤ 1)
    (hL : sx (1/4) L ≤ 1) (hR : sx (1/4) R ≤ 1) (hM : ‖M‖ ≤ 1)
    (hu : sx (1/4) (L-U) ≤ δ) (hv : sx (1/4) (R-V) ≤ δ) :
    matHsNorm (L*M*R - U*M*V) ≤ 3*δ := by
  have hU : sx (1/4) U ≤ 2 := by
    have he := sx_triangle (by norm_num : (0:ℝ)<1/4) (by norm_num) L ((-1:ℂ) • (L-U))
    rw [sx_smul (by norm_num : (0:ℝ) ≤ 1/4),neg_one_smul,← sub_eq_add_neg,
      sub_sub_cancel,norm_neg,norm_one,one_mul] at he
    linarith
  rw [show L*M*R - U*M*V = (L-U)*M*R + U*M*(R-V) by
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub];abel]
  refine (hs_triangle _ _).trans ?_
  have h₁ := (quarter_pair (L-U) M R hM).trans
    ((mul_le_of_le_one_right (sx_nonneg _ _) hR).trans hu)
  have h₂ := (quarter_pair U M (R-V) hM).trans
    (mul_le_mul hU hv (sx_nonneg _ _) (by norm_num))
  linarith


end JointAreaLaws
