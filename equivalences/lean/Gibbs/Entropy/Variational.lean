import Gibbs.Entropy.Coordinates
import Gibbs.Entropy.Comparison

/-!
# A variational principle for quantum relative entropy

The optimizer uses both spectral bases. Keeping the exact square remainder
also makes the loss under a restriction accessible.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State

lemma square_gap {p q t : ℝ} (z w : ℂ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    p^2 / denom p q t * ‖w‖^2 - (2*p*(w*z).re - denom p q t * ‖z‖^2) =
      denom p q t * ‖z - ((p / denom p q t : ℝ) : ℂ) * star w‖^2 := by
  by_cases n : p = 0
  · simp [n]
  have e : 0 < denom p q t := add_pos_of_pos_of_nonneg
    (mul_pos ht.1 (hp.lt_of_ne (Ne.symm n))) (mul_nonneg (sub_nonneg.mpr ht.2.le) hq)
  generalize denom p q t = a at e ⊢
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)
variable {t : ℝ}

def optimum (t : ℝ) : Op ι :=
  Matrix.of fun j i => ((ρ.p i / denom (ρ.p i) (σ.p j) t : ℝ) : ℂ) * star (ρ.overlap σ i j)

def optimizer (t : ℝ) := σ.U * ρ.optimum σ t * ρ.Uᴴ

theorem trial_gap (ht : t ∈ Set.Ioo (0:ℝ) 1) (X : Op ι) :
    ρ.flux σ t - ρ.trial σ t X =
      ∑ i, ∑ j, denom (ρ.p i) (σ.p j) t * ‖ρ.mixed σ X j i - ρ.optimum σ t j i‖^2 := by
  simp only [flux, trial_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    square_gap _ _ (ρ.pos i) (σ.pos j) ht

theorem trial_le (ht : t ∈ Set.Ioo (0:ℝ) 1) (X : Op ι) :
    ρ.trial σ t X ≤ ρ.flux σ t := by
  rw [← sub_nonneg, ρ.trial_gap σ ht]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
  exact add_nonneg (mul_nonneg ht.1.le (ρ.pos i)) (mul_nonneg (sub_nonneg.mpr ht.2.le) (σ.pos j))

theorem trial_max (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ρ.trial σ t (ρ.optimizer σ t) = ρ.flux σ t := by
  symm
  rw [← sub_eq_zero, ρ.trial_gap σ ht]
  simp [optimizer, mixed_surj]

theorem covered_nonneg (h : ρ.Covered σ) : 0 ≤ ρ.entropy σ := by
  apply Profile.constant.compare (ρ.profile σ h)
  intro u hu
  apply le_trans _ (ρ.trial_le σ hu 1)
  simp [trial]
  linarith

end Gibbs.State
