import Gibbs.Spectral.Gap

/-! # Subtracting the constant mode -/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace Energy
variable (D : Energy ι)

omit [Nonempty ι] in
def observe (A : Op ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := D.form A
      map_add' := D.form_add A
      map_smul' := fun z B => D.form_smul A B z }

omit [Nonempty ι] in
@[simp] lemma observe_apply (A B : Op ι) : D.observe A B = D.form A B := rfl

def center (A : Op ι) := A - D.gibbs.mean A • (1 : Op ι)

lemma center_mean (A : Op ι) : D.gibbs.mean (D.center A) = 0 := by
  rw [center,← State.meanMap_apply,map_sub,State.meanMap_apply,State.meanMap_apply,
    State.mean_smul,State.mean_one,mul_one,sub_self]

lemma center_bound (A : Op ι) : ‖D.center A‖ ≤ 2*‖A‖ := by
  unfold center
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_one,mul_one,two_mul]
  exact add_le_add le_rfl (D.gibbs.mean_bound A)

lemma center_form {A B : Op ι} (h : D.gibbs.mean B = 0) :
    D.form (D.center A) B = D.form A B := by
  rw [center,sub_eq_add_neg,← neg_smul,D.form_add_left,D.form_smul_left,
    D.form_one,h,mul_zero,add_zero]

lemma form_right (A : Op ι) : D.form A 1 = conj (D.gibbs.mean A) := by
  rw [← D.form_one, D.form_star]

lemma centered_time {L : Generator ι} (u : L 1 = 0) (s : Stationary L D.gibbs)
    (A B : Op ι) (t : ℝ) :
    D.form (D.center A) (flow L t (D.center B)) =
      D.form A (flow L t B) - conj (D.gibbs.mean A)*D.gibbs.mean B := by
  rw [D.center_form ((flow_stationary L s t _).trans (D.center_mean B)),center,
    map_sub,map_smul,flow_unital L u,D.form_sub,D.form_smul,D.form_right,mul_comm]

omit [Nonempty ι] in
lemma form_symmetric (A B : Op ι) : D.form Bᴴ A = D.symmetric B A := by
  rw [form,kms,conjTranspose_conjTranspose,symmetric]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm D.root]
  simp only [Matrix.mul_assoc]

end Energy

variable {d : ℕ} {S : Sample d} {γ t : ℝ}

theorem GapAt.long_time (g : GapAt S.sampler S.target γ) (ht : 0 ≤ t)
    (A B : Op S.Space) :
    ‖S.energy.form A (flow S.sampler t B) - conj (S.target.mean A)*S.target.mean B‖ ≤
      4 * exp (-γ*t) * ‖A‖ * ‖B‖ := by
  have p := GapAt.kms_decay (S := S) g ht (S.energy.center A) (S.energy.center B)
    (S.energy.center_mean A) (S.energy.center_mean B)
  rw [S.energy.centered_time S.unital S.stationary] at p
  refine p.trans ?_
  have q := mul_le_mul (S.energy.center_bound A) (S.energy.center_bound B)
    (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left q (exp_nonneg _)).trans (le_of_eq (by ring))

end Gibbs
