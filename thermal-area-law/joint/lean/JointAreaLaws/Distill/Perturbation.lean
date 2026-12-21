import JointAreaLaws.Distill.SignedAverage
import JointAreaLaws.Distill.Supply

/-! Centering the score before applying trace-norm duality gives
stability up to a fixed trace-distance error. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Matrix Gibbs CkgGap
open scoped Matrix.Norms.L2Operator

theorem spectral_test {E : Type} [Fintype E] [DecidableEq E]
    (H : Energy E) (f : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |f i| ≤ c) :
    ∑ i,H.E i * f i ≤ c * trNorm H.mat := by
  let Z := H.U * diagonal (fun i => (f i:ℂ)) * H.Uᴴ
  have hz : opNorm Z ≤ c := by
    unfold Z
    rw [opNorm,CStarRing.norm_mul_mem_unitary _
      (show H.Uᴴ ∈ unitary (Op E) from Unitary.star_mem H.unit),
      CStarRing.norm_mem_unitary_mul _ H.unit,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hc]
    intro i;simpa using h i
  have he : (Z * H.mat).trace.re = ∑ i,H.E i * f i := by
    unfold Z
    rw [Matrix.mul_assoc,trace_mul_cycle,energy_diag,
      diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [← he]
  exact (Complex.re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm Z H.mat).trans
    (mul_le_mul_of_nonneg_right hz (trNorm_nonneg _)))

namespace Decoder
variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

variable [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
  {Y : Type} [Fintype Y]
  (W : Decoder A B U V I) (M : Mix A B X) (N : Mix A B Y)

omit [Nonempty A] [Nonempty B] in
theorem signed_bound (H : Energy (A × B)) (he : H.mat = M.mat-N.mat)
    (ht : H.mat.trace = 0) (hk : 100000000000 ≤ Fintype.card I)
    [Nonempty (A × B)] :
    W.expected M - W.expected N ≤
      (51/100) * Fintype.card I * trNorm (M.mat-N.mat) := by
  let k := (Fintype.card I:ℝ)
  let f (i : A × B) := W.reward (fun a => H.U a i) - k/2
  have hh (i) : |f i| ≤ 51/100 * k := by
    have hr := W.reward_range hk (column H.gibbs i)
    rw [norm_column,mul_one,mul_one] at hr
    change |W.reward (column H.gibbs i) - k/2| ≤ _
    unfold k; rw [abs_le];constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have h := spectral_test H f (by unfold k;positivity) hh
  have hz : ∑ i,H.E i = 0 := by rw [← trace_energy,ht];rfl
  simp only [f,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero] at h
  rw [W.spectral M N H he,he] at h
  exact h

theorem expected_continuity (hk : 100000000000 ≤ Fintype.card I) :
    W.expected M - W.expected N ≤
      (51/100) * Fintype.card I * trNorm (M.mat-N.mat) := by
  have herm {T : Type} [Fintype T] (u : Mix A B T) : u.mat.IsHermitian := by
    ext x y
    simp only [conjTranspose_apply,Mix.mat,of_apply,moment,star_sum,star_mul',star_star]
    exact sum_congr rfl fun i _ => by simp only [Complex.star_def,Complex.conj_ofReal];ring
  have ht {T : Type} [Fintype T] (u : Mix A B T) : u.mat.trace=1 := by
    rw [Matrix.trace]
    simp only [Mix.mat,diag_apply,of_apply,moment]
    rw [sum_comm]
    have h (i) : ∑ x, (u.p i:ℂ)*u.ket i x * star (u.ket i x) = (u.p i:ℂ) := by
      simp_rw [mul_assoc,mul_comm (u.ket i _)]
      rw [← mul_sum,show (∑ x,star (u.ket i x)*u.ket i x) = _ from br_self _,u.norm]
      simp
    simp_rw [h,← Complex.ofReal_sum,u.total,Complex.ofReal_one]
  let H := Energy.ofHermitian (M.mat-N.mat) ((herm M).sub (herm N))
  have he : H.mat = M.mat-N.mat := Energy.ofHermitian_mat _ _
  exact W.signed_bound M N H he (by rw [he,trace_sub,ht,ht,sub_self]) hk

end Decoder
end JointAreaLaws.Distill
