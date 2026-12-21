import JointAreaLaws.Sharp.Tail

/-! Use more slabs than are required for the Schmidt-sum bound. The unused powers of the minor size pay for the desired residual. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder

theorem minor_trade {n u j : ℕ} {V E : ℝ} (hn : 0 < n) (hj : j ≤ u)
    (he : E + V*j ≤ 4*u*log n) :
    exp E / (n:ℝ)^(4*(2*u)) ≤ exp (-V*j)/(n:ℝ)^(4*j) := by
  have hp : (0:ℝ) < n := by positivity
  have hlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (exp_pos _).ne' (by positivity),
    log_div (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) hlog]

namespace Net
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {k j u r : ℕ} {W : Fin k → Type}
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
  {E : Energy (Space ι κ W)} {b V : ℝ} {z : ℂ}

theorem LayerCost.thin (hc : LayerCost E b) (hj : 0 < j) (hju : j ≤ u)
    (hk : k = 8*(2*u)) (hz : 0 < z.re) (hz' : z.re < 1)
    (ht : ∀ n : ℕ,r < n → 4*b*‖z‖^2/(z.re*j) + V*j ≤ 4*u*log n)
    (a d : Layer W) :
    Sparse (1/z.re) (block (cp E.gibbs z) a d) r
      (16 * exp (z.re*(5 * log (Fintype.card (Layer W)) + 2*log 16 +
        4*b/(2*u)/(2*u))-V)) := by
  obtain ⟨D,G,hle,hzK⟩ := hc.reference (by omega : 0 < 2*u) hk
  let K := exterior W D G
  have he : SmallMinors (1/(1-z.re)) (block (coupled E K z z) a d) r (exp (-V)) := by
    intro P hn
    have h := coupled_minor_at hc D G hle hj hk hz hz' a d P (by omega)
      (minor_trade (by omega : 0 < P.size) hju (ht _ hn))
    rw [mul_div_cancel_right₀ _ (by positivity : (j:ℝ) ≠ 0)] at h
    exact h
  have h := he.tail (exp_pos _) ((one_lt_div hz).mpr hz') (by simp)
  rw [coupled_same E K z]
  apply (h.smul (by positivity : 0 < 1/z.re)
    (Complex.exp ((log K.Z-log E.Z:ℝ)*z))).mono le_rfl
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    mul_left_comm,← exp_add,sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  unfold K
  push_cast at hzK
  linarith [mul_le_mul_of_nonneg_left hzK hz.le]

end Net

end JointAreaLaws
