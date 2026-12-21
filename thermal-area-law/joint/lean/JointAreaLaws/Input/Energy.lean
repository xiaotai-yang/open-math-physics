import JointAreaLaws.Input.Reconstruction
import JointAreaLaws.Input.Fast

/-! The decoded dimensionless Hamiltonian. All local terms share the same binary scale, while the real-time clock has its own independently rounded numerator. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {d R k : ℕ}

def regionCap (R : ℕ) := 2*R+1
def many (R : ℕ) := 2^(regionCap R)
def errorCost (d R k : ℕ) : ℝ := many R*(1+2*(d:ℝ)^(regionCap R))+4*(d:ℝ)^k

theorem cost_pos (d R k : ℕ) : 0 < errorCost d R k := by
  unfold errorCost many;positivity

namespace Source
variable (S : Source d R)

def model := ∑ Z ∈ S.zs.toFinset,adjusted S.p Z (S.term Z)
def B := beta S.p S.b

theorem hermitian : S.model.IsHermitian :=
  Field.sum_h _ _ fun _ => adjusted_h _ _ _

def energy := Energy.ofHermitian ((S.B:ℂ) • S.model)
  (S.hermitian.smul (by simp [IsSelfAdjoint]))

theorem mat : S.energy.mat = (S.B:ℂ) • S.model := Energy.ofHermitian_mat _ _

theorem support_size {Z : S.Λ.Region} (h : Z ∈ S.zs) : Z.card ≤ regionCap R := by
  simpa [regionCap] using Box.card_range (S.H.range Z ((S.present _).mp h))

theorem supported (Z : S.Λ.Region) : S.Λ.Supported Z (S.term Z) := by
  obtain ⟨M,h⟩ := S.H.support Z
  refine ⟨(S.b:ℂ)⁻¹ • M,?_⟩
  rw [term,h];exact (map_smul (onFactor (S.Λ.split Z).symm) _ M).symm

theorem symm (Z : S.Λ.Region) : (S.term Z).IsHermitian :=
  (S.H.hermitian _).smul (by simp [IsSelfAdjoint])

theorem total :
    ∑ Z ∈ S.zs.toFinset,S.term Z = (S.b:ℂ)⁻¹ • S.H.E.mat := by
  rw [S.H.total,Finset.smul_sum]
  apply sum_subset (subset_univ _)
  intro Z _ h
  have he : S.H.term Z = 0 := by simpa [S.present] using h
  rw [term,he,smul_zero]

theorem ideal_norm : ‖(S.b:ℂ)⁻¹ • S.H.E.mat‖ ≤ S.Λ.length * (many R:ℝ) := by
  rw [← S.total]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun Z _ => S.norm Z)).trans
  rw [sum_const,nsmul_eq_mul,mul_one,List.toFinset_card_of_nodup S.once]
  exact_mod_cast S.count

theorem model_error :
    ‖S.model-(S.b:ℂ)⁻¹ • S.H.E.mat‖ ≤
      S.Λ.length * (many R:ℝ) * allowance d (regionCap R) S.p := by
  rw [← S.total,model,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => allowance d (regionCap R) S.p) ?_).trans
  · rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup S.once]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.count) (allowance_pos _ _ _)
  intro Z hz
  exact (adjusted_error S.p (S.supported Z) (S.symm Z)).trans
    (allowance_mono (dim S.Λ) (S.support_size (List.mem_toFinset.mp hz)))

def loss (S : Source d R) (k : ℕ) (s : ℝ) :=
  errorCost d R k * (S.Λ.length*(2+S.b+|S.b*s|)*tiny S.p)

theorem loss_pos (k : ℕ) (s : ℝ) : 0 < S.loss k s := by
  have ht := cost_pos d R k
  have hb := S.positive
  have hp := tiny_pos S.p
  unfold loss Box.length;positivity

theorem scale_error (k : ℕ) (s : ℝ) {v w : ℝ}
    (hw : |w| ≤ 2+S.b+|S.b*s|) (hv : |w-v| ≤ tiny S.p) :
    ‖(w:ℂ) • S.model - (v:ℂ) • ((S.b:ℂ)⁻¹ • S.H.E.mat)‖ ≤ S.loss k s := by
  let M := (S.b:ℂ)⁻¹ • S.H.E.mat
  let t := 2+S.b+|S.b*s|
  have ht : 1 ≤ t := by unfold t;linarith [S.positive,abs_nonneg (S.b*s)]
  have he : (w:ℂ) • S.model - (v:ℂ) • M =
      (w:ℂ) • (S.model-M) + ((w-v:ℝ):ℂ) • M := by
    rw [Complex.ofReal_sub,sub_smul,smul_sub];abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hn := tiny_pos S.p
  apply (add_le_add (mul_le_mul hw S.model_error (norm_nonneg _) (zero_le_one.trans ht))
    (mul_le_mul hv S.ideal_norm (norm_nonneg _) hn.le)).trans
  unfold allowance loss errorCost
  have hu := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ tiny S.p*S.Λ.length*(many R:ℝ) by positivity)
  unfold t at *
  linarith [show 0 ≤ 4*(d:ℝ)^k*(S.Λ.length*(2+S.b+|S.b*s|)*tiny S.p) by
    have := S.positive;positivity]

theorem thermal_error (k : ℕ) (s : ℝ) : ‖S.energy.mat - S.H.E.mat‖ ≤ S.loss k s := by
  have hb := beta_error S.p S.b
  have hh : tiny S.p ≤ 1 := Numeric.penalty_le _
  have he := S.scale_error k s (v := S.b) (w := S.B)
    (by unfold B;rw [abs_of_pos (beta_pos S.p S.positive)];linarith [abs_nonneg (S.b*s),hb.2])
    (by rw [abs_le];unfold B;constructor <;> linarith [hb.1,hb.2,tiny_pos S.p])
  rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr S.positive.ne')] at he
  rw [mat,← Complex.ofReal_ratCast];exact he

theorem real_error (k : ℕ) (s : ℝ) :
    ‖(↑((time S.p (S.b*s):ℝ)/S.B):ℂ) • S.energy.mat - (s:ℂ) • S.H.E.mat‖ ≤ S.loss k s := by
  have he := S.scale_error k s (v := S.b*s) (w := (time S.p (S.b*s):ℝ))
    (by linarith [time_bound S.p (S.b*s),S.positive,
      show tiny S.p ≤ 1 from Numeric.penalty_le _]) (read_abs _ _)
  have h₀ : (S.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.positive.ne'
  have h₁ : ((S.B:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_pos S.p S.positive).ne'
  rw [mat,← Complex.ofReal_ratCast,Complex.ofReal_div,smul_smul,div_mul_cancel₀ _ h₁]
  rw [Complex.ofReal_mul,smul_smul,mul_comm (S.b:ℂ),mul_inv_cancel_right₀ h₀] at he
  exact he

end Source


end JointAreaLaws.Input
