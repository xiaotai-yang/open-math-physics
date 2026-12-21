import JointAreaLaws.Rates.Contract

/-! Translating a Schatten estimate for unnormalized evolution into a Hilbert-Schmidt estimate for an inserted probe. The partition phase cancels in the product. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {E : Energy X} {z : ℂ} {A B V : Op X} {δ : ℝ}

def scalar (E : Energy X) := Real.exp (-(Real.log E.Z/2))
def normed (E : Energy X) (A : Op X) := (scalar E:ℂ) • A
def exactWord (E : Energy X) (z : ℂ) (V : Op X) :=
  cp E.gibbs z * V * (cp E.gibbs z)ᴴ
def Estimate (E : Energy X) (z : ℂ) (A : Op X) (δ : ℝ) :=
  sx z.re (A - heat E z) ≤ δ*Process.volume E z.re

omit [Nonempty X] in
theorem scalar_pos (E : Energy X) : 0 < scalar E := Real.exp_pos _
theorem scalar_identity (E : Energy X) : scalar E * scalar E * E.Z = 1 := by
  rw [scalar,← Real.exp_add,← show exp (log E.Z) = E.Z from exp_log E.Z_pos,← Real.exp_add]
  simp only [Real.log_exp]
  ring_nf;exact exp_zero

theorem cp_bound (E : Energy X) (hz : z.re = 1/4) : sx (1/4) (cp E.gibbs z) ≤ 1 := by
  rw [← hz]
  exact (unitBall_iff ..).mp (cp_ball E.gibbs (by linarith))

theorem word_bound (E : Energy X) (hz : z.re = 1/4) (hv : ‖V‖ ≤ 1) :
    matHsNorm (exactWord E z V) ≤ 1 := by
  apply (quarter_pair _ _ _ hv).trans
  rw [Port.sx_adj]
  exact mul_le_one₀ (cp_bound _ hz) (sx_nonneg _ _) (cp_bound _ hz)

theorem half_bound (E : Energy X) : matHsNorm (cp E.gibbs (1/2)) ≤ 1 := by
  rw [← sx_half]
  have he := (unitBall_iff ..).mp (cp_ball E.gibbs (z := 1/2) (by norm_num))
  simpa using he

theorem estimate_half (h : Estimate E (1/2) A δ) :
    matHsNorm (normed E A - cp E.gibbs (1/2)) ≤ δ := by
  have hu := normalize_error (z := 1/2) (by norm_num) h
  have he : Complex.exp (-(log E.Z*(1/2:ℂ))) = (scalar E:ℂ) := by
    rw [scalar,Complex.ofReal_exp];push_cast;congr 1;ring
  rw [he] at hu;norm_num [sx_half] at hu
  exact hu

omit [Nonempty X] in
theorem phase_cancel (E : Energy X) (hz : z.re = 1/4) (A V : Op X) :
    let c := Complex.exp (-(log E.Z*z))
    (c • A) * V * (c • A)ᴴ = normed E (A*V*Aᴴ) := by
  intro c
  have he : c*star c = (scalar E:ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    unfold c
    rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hz,
      zero_mul,sub_zero,sq,← exp_add,scalar]
    congr 2;ring
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]
  rfl

omit [Nonempty X] in
theorem sx_rev {t : ℝ} (ht : 0 ≤ t) (A B : Op X) : sx t (B-A) = sx t (A-B) := by
  rw [show B-A = (-1:ℂ) • (A-B) by rw [neg_one_smul,neg_sub],sx_smul ht,norm_neg,norm_one,one_mul]

omit [Nonempty X] in
theorem hs_rev (A B : Op X) : matHsNorm (B-A) = matHsNorm (A-B) := by
  rw [← sx_half,← sx_half];exact sx_rev (by norm_num) _ _

theorem estimate_probe (h : Estimate E z A δ) (hz : z.re = 1/4) (hδ : δ ≤ 1)
    (hv : ‖V‖ ≤ 1) :
    matHsNorm (normed E (A*V*Aᴴ)-exactWord E z V) ≤ 3*δ := by
  let B := Complex.exp (-(log E.Z*z)) • A
  have he : sx (1/4) (cp E.gibbs z - B) ≤ δ := by
    rw [← hz,sx_rev (by linarith)]
    exact normalize_error (by linarith) h
  have hh := quarter_error hδ (cp_bound E hz) (R := (cp E.gibbs z)ᴴ)
    (by rw [Port.sx_adj];exact cp_bound E hz) hv he (V := Bᴴ)
    (by rw [← conjTranspose_sub,Port.sx_adj];exact he)
  unfold B at hh
  rw [phase_cancel E hz A V] at hh
  rw [hs_rev]
  exact hh


end JointAreaLaws.Rates
