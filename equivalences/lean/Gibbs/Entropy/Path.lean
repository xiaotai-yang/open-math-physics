import Gibbs.Quantum.Gibbs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiating relative entropy in two spectral frames

The path uses the scalar denominators t pᵢ + (1-t) qⱼ, with no commutation
requirement. Its derivative is a quadratic optimization problem. Null
eigenvalues are retained and the endpoint condition is explicit.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

/-- The support of ρ lies in that of σ. -/
def Covered := ∀ i j, ρ.p i ≠ 0 → ρ.overlap σ i j ≠ 0 → 0 < σ.p j

lemma covered_of_faithful (h : σ.Faithful) : ρ.Covered σ := fun _ j _ _ => h j

def denom (p q t : ℝ) := t*p + (1-t)*q

def along (t : ℝ) :=
  ∑ i, ∑ j, ρ.p i * (log (ρ.p i) - log (denom (ρ.p i) (σ.p j) t)) *
    ‖ρ.overlap σ i j‖^2

def flux (t : ℝ) :=
  ∑ i, ∑ j, (ρ.p i)^2 / denom (ρ.p i) (σ.p j) t * ‖ρ.overlap σ i j‖^2

lemma along_zero : ρ.along σ 0 = ρ.entropy σ := by
  simp only [along,denom,zero_mul,sub_zero,one_mul,zero_add,entropy_spectral]

lemma along_one : ρ.along σ 1 = 0 := by simp [along,denom]

lemma denom_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < denom p q t := by
  unfold denom
  rcases ht.1.eq_or_lt with e|e
  · rw [← e,zero_mul,sub_zero,one_mul,zero_add]
    exact hq
  exact add_pos_of_pos_of_nonneg (mul_pos e hp) (mul_nonneg (sub_nonneg.mpr ht.2) hq.le)

lemma coeff_deriv {p q t : ℝ} {z : ℂ} (hp : 0 ≤ p)
    (h : p ≠ 0 → z ≠ 0 → 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun s => p * (log p - log (denom p q s)) * ‖z‖^2)
      (p * -((p-q)/denom p q t) * ‖z‖^2) t := by
  by_cases n : p = 0
  · simpa only [n,zero_mul] using (hasDerivAt_const t (0:ℝ))
  by_cases k : z = 0
  · simpa [k] using (hasDerivAt_const t (0:ℝ))
  have hd : HasDerivAt (denom p q) (p-q) t := by
    simpa only [denom,one_mul,neg_mul,← sub_eq_add_neg] using
      (((hasDerivAt_id' t).mul_const p).add (((hasDerivAt_id' t).const_sub 1).mul_const q))
  have e := denom_pos (hp.lt_of_ne (Ne.symm n)) (h n k) ht
  exact (((hd.log e.ne').const_sub (log p)).const_mul p).mul_const _

theorem along_deriv (h : ρ.Covered σ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (ρ.along σ)
      (∑ i, ∑ j, ρ.p i * -((ρ.p i - σ.p j) / denom (ρ.p i) (σ.p j) t) *
        ‖ρ.overlap σ i j‖^2) t :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => coeff_deriv (ρ.pos i) (h i j) ht

lemma along_cts (h : ρ.Covered σ) : ContinuousOn (ρ.along σ) (Set.Icc 0 1) :=
  fun _ ht => (ρ.along_deriv σ h ht).continuousAt.continuousWithinAt


lemma flux_identity {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    p * -((p-q)/denom p q t) * (1-t) = p - p^2 / denom p q t := by
  by_cases n : p = 0
  · simp [n]
  have e : 0 < denom p q t := add_pos_of_pos_of_nonneg
    (mul_pos ht.1 (hp.lt_of_ne (Ne.symm n))) (mul_nonneg (sub_nonneg.mpr ht.2.le) hq)
  field_simp
  unfold denom
  ring

theorem along_slope (h : ρ.Covered σ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (ρ.along σ) ((1 - ρ.flux σ t)/(1-t)) t := by
  have k := ρ.along_deriv σ h (Set.Ioo_subset_Icc_self ht)
  refine k.congr_deriv ?_
  rw [eq_div_iff (sub_pos.mpr ht.2).ne']
  have u := (ρ.weighted_row σ ρ.p).trans ρ.sum
  nth_rw 2 [← u]
  rw [flux, ← sum_sub_distrib, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, flux_identity (ρ.pos i) (σ.pos j) ht, sub_mul]

end Gibbs.State
