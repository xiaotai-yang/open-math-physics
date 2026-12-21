import ThermalSeparability.Repetition.Postselection
import JointAreaLaws.Tilt

/-!
Use the normalized test exp(t M)/Z. Normalization cancels between the
derivative and the repeated score. This choice works directly with
Hermitian contractions, so no conversion to effects is necessary.
-/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem remainder {t u : ℝ} (hu : |u| ≤ t) (ht : t ≤ 1) :
    exp u ≤ 1+u+exp 1*t^2 := by
  have hs : u^2 ≤ t^2 := sq_le_sq.mpr (hu.trans (le_abs_self _))
  have he := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
  rcases le_total 0 u with h|h
  · have hd := exp_le_exp.mpr ((le_abs_self u).trans (hu.trans ht))
    linarith [exp_remainder u h,mul_le_mul hs hd (exp_pos _).le (sq_nonneg _)]
  have hw := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [←exp_add,neg_add_cancel,exp_zero] at hw
  have hg := mul_le_mul_of_nonpos_left (add_one_le_exp u) h
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg t)]

namespace Frame

variable (E : Energy A)
def matrix (f : A → ℝ) := E.U * diagonal (fun i => (f i:ℂ)) * E.Uᴴ

theorem le {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : matrix E f ≤ matrix E g := by
  rw [matrix,matrix,Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨by simpa using h i,by simp⟩

theorem const (t : ℝ) : matrix E (fun _ => t) = (t:ℂ) • (1:Op A) := by
  rw [matrix,show diagonal (fun _ : A => (t:ℂ)) = (t:ℂ) • (1:Op A) by
    ext i j : 1
    by_cases h : i = j <;> simp [h]]
  rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,E.U_mul_star]

theorem add (f g : A → ℝ) :
    matrix E (fun i => f i + g i) = matrix E f + matrix E g := by
  simp only [matrix,Complex.ofReal_add,←diagonal_add,Matrix.mul_add,Matrix.add_mul]

theorem neg : matrix E (fun i => -E.E i) = -E.mat := by
  simp only [matrix,Energy.mat,Complex.ofReal_neg,←diagonal_neg,Matrix.mul_neg,Matrix.neg_mul]

theorem smul (c : ℝ) (f : A → ℝ) :
    matrix E (fun i => c*f i) = (c:ℂ) • matrix E f := by
  rw [matrix,matrix,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  simp only [Complex.ofReal_mul]
  rfl

variable [Nonempty A]

theorem gibbs : E.gibbs.mat = matrix E (fun i => exp (-E.E i - log E.Z)) := by
  unfold State.mat State.eval
  simp only [id, matrix, exp_sub,exp_log E.Z_pos]
  rfl

theorem log : E.gibbs.eval Real.log = -E.mat + ((-Real.log E.Z:ℝ):ℂ) • (1:Op A) := by
  have e : E.gibbs.eval Real.log = matrix E (fun i => -E.E i + -Real.log E.Z) := by
    unfold State.eval matrix
    simp only [E.log_gibbs,sub_eq_add_neg]
    rfl
  rw [e, Frame.add E (fun i => -E.E i) (fun _ => -Real.log E.Z), Frame.neg, Frame.const]

end Frame

structure Weak (σ : State A) (M : Op A) (t z : ℝ) : Prop where
  faithful : σ.Faithful
  lower : (exp (-t-z):ℂ) • (1 : Op A) ≤ σ.mat
  upper : σ.mat ≤ (exp (t-z):ℂ) • (1 : Op A)
  test : ∀ ρ : State A, (ρ.mean σ.mat).re ≤ exp (t*(ρ.mean M).re + exp 1*t^2 - z)
  log : ∀ ρ : State A, (ρ.mean (σ.eval Real.log)).re = t*(ρ.mean M).re - z

theorem weak_test [Nonempty A] {M : Op A} (hh : M.IsHermitian) (hn : ‖M‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : ∃ (σ : State A) (z : ℝ), Weak σ M t z := by
  let E := Energy.ofHermitian (-((t:ℂ) • M))
    ((hh.smul (show IsSelfAdjoint (t:ℂ) by simp [IsSelfAdjoint])).neg)
  have he : -E.mat = (t:ℂ) • M := by unfold E; rw [Energy.ofHermitian_mat];exact neg_neg _
  have hb (i : A) : |E.E i| ≤ t := by
    apply (E.energy_bound i).trans
    rw [← norm_neg,he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hn
  refine ⟨E.gibbs, Real.log E.Z,E.faithful,?_,?_,?_,?_⟩
  · rw [Frame.gibbs,← Frame.const E]
    apply Frame.le
    intro i
    exact exp_le_exp.mpr (by linarith [(abs_le.mp (hb i)).2])
  · rw [Frame.gibbs,← Frame.const E]
    apply Frame.le
    intro i
    exact exp_le_exp.mpr (by linarith [(abs_le.mp (hb i)).1])
  · intro ρ
    let z := Real.log E.Z
    have h : E.gibbs.mat ≤ (exp (-z):ℂ) •
        (1+(t:ℂ) • M + ((exp 1*t^2:ℝ):ℂ) • (1 : Op A)) := by
      rw [Frame.gibbs,← he, ← Frame.neg E,← Frame.const E (exp 1*t^2),
        show (1:Op A) = Frame.matrix E (fun _ => 1) by rw [Frame.const];simp,
        ← Frame.add,← Frame.add,← Frame.smul]
      apply Frame.le
      intro i
      rw [sub_eq_neg_add,exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact remainder (by rw [abs_neg]; exact hb i) ht'
    apply (mean_mono_re ρ h).trans
    simp only [State.mean_smul,State.mean_add,State.mean_one,Complex.re_ofReal_mul,Complex.add_re,
      mul_one,Complex.one_re,Complex.ofReal_re]
    rw [show t*(ρ.mean M).re + exp 1*t^2 - Real.log E.Z =
      -z + (t*(ρ.mean M).re + exp 1*t^2) by unfold z;ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t*(ρ.mean M).re + exp 1*t^2)])
      (exp_pos _).le
  · intro ρ
    rw [Frame.log,he,State.mean_add,State.mean_smul,State.mean_smul,State.mean_one,mul_one,
      Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,sub_eq_add_neg]

end ThermalSeparability.Repetition
