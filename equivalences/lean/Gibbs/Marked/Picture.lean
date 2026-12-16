import Gibbs.Mask.Local

/-! # The interaction picture centered at one half -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Marked
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D V H W : Op ι} {a b s t : ℝ}

def time (t : ℝ) (D : Op ι) := exp (t • D)
def move (D : Op ι) (t : ℝ) (V : Op ι) := time t D * V * time (-t) D
def frame (D V : Op ι) (t : ℝ) := time (t-1/2) D * time t (-(D+V)) * time (1/2) D
def relative (D V : Op ι) := time (1/2) D * exp (-(D+V)) * time (1/2) D

@[simp] lemma time_zero (D : Op ι) : time 0 D = 1 := by unfold time;erw [zero_smul,exp_zero]
@[simp] lemma time_nil (t : ℝ) : time t (0 : Op ι) = 1 := by unfold time;erw [smul_zero,exp_zero]

lemma time_pair (a b : ℝ) (D : Op ι) : time a D * time b D = time (a+b) D := by
  erw [time,time,time,add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl D).smul_left a).smul_right b)).symm

lemma time_add (h : Commute D H) (t : ℝ) :
    time t (D+H) = time t D * time t H := by
  erw [time,time,time,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left t).smul_right t)

@[simp] lemma cancel (t : ℝ) (D : Op ι) : time (-t) D * time t D = 1 := by
  rw [time_pair,neg_add_cancel,time_zero]

lemma opposite (D : Op ι) (t : ℝ) : time t D * time (-t) D = 1 := by
  rw [time_pair,add_neg_cancel,time_zero]

lemma time_herm (h : D.IsHermitian) (t : ℝ) : (time t D).IsHermitian :=
  (h.smul (show IsSelfAdjoint t from star_trivial _)).exp

lemma rel_herm (h : D.IsHermitian) (k : V.IsHermitian) : (relative D V).IsHermitian := by
  rw [relative,IsHermitian,conjTranspose_mul,conjTranspose_mul,(time_herm h _).eq,
    ((h.add k).neg.exp).eq,Matrix.mul_assoc]

lemma frame_zero (D V : Op ι) : frame D V 0 = 1 := by
  rw [frame,zero_sub,time_zero,Matrix.mul_one,cancel]

lemma frame_one (D V : Op ι) : frame D V 1 = relative D V := by
  unfold frame relative time
  erw [show (1:ℝ)-1/2=1/2 by norm_num,one_smul]

lemma time_neg (D : Op ι) : exp (-D) = time (-1) D := by unfold time;erw [neg_one_smul]

@[simp] lemma rel_nil (D : Op ι) : relative D 0 = 1 := by
  rw [relative,add_zero,time_neg,time_pair,time_pair,show (1:ℝ)/2 + -1 + 1/2 = 0 by norm_num,
    time_zero]

variable [Nonempty ι]

lemma cost (D : Op ι) : ‖exp D‖ ≤ Real.exp ‖D‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) D).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖D‖) ?_
  intro n
  apply le_trans (norm_smul_le _ _)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((n.factorial : ℝ)⁻¹)),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

lemma move_cost (c : |t| ≤ 1) (k : ‖D‖ ≤ a) (V : Op ι) :
    ‖move D t V‖ ≤ Real.exp (2*a) * ‖V‖ := by
  have l (s : ℝ) (j : |s| ≤ 1) : ‖time s D‖ ≤ Real.exp a := by
    apply le_trans (cost _)
    rw [Real.exp_le_exp]
    apply le_trans (norm_smul_le s D)
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) j).trans k
  rw [move,two_mul,Real.exp_add,mul_right_comm (Real.exp _)]
  exact (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (l _ c) (norm_nonneg _)))
    (l _ (by rwa [abs_neg])) (norm_nonneg _) (by positivity))


end Gibbs.Marked
