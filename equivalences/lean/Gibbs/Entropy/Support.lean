import Gibbs.Entropy.Variational

/-!
# The singular reference at the endpoint

The trial values at t = 0 have a finite upper bound precisely when the
reference covers the input. This characterization transports the support
condition under channels without taking an inverse.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

theorem endpoint_trial (h : ρ.Covered σ) (X : Op ι) :
    ρ.trial σ 0 X ≤ ρ.flux σ 0 := by
  rw [trial_sum,flux]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [denom, zero_mul, sub_zero, one_mul, zero_add]
  by_cases n : ρ.p i = 0
  · simp [n,mul_nonneg (σ.pos j) (sq_nonneg _)]
  by_cases k : ρ.overlap σ i j = 0
  · simp [k,mul_nonneg (σ.pos j) (sq_nonneg _)]
  have p := h i j n k
  let z := ρ.mixed σ X j i
  let w := ρ.overlap σ i j
  calc
    _ ≤ 2 * ρ.p i * (‖w‖*‖z‖) - σ.p j * ‖z‖^2 := by
      have e := Complex.re_le_norm (w*z)
      rw [norm_mul] at e
      exact sub_le_sub (mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num) (ρ.pos i))) le_rfl
    _ ≤ _ := by
      change _ ≤ ρ.p i ^ 2 / σ.p j * ‖w‖^2
      field_simp
      nlinarith [sq_nonneg (ρ.p i * ‖w‖ - σ.p j * ‖z‖)]

lemma trial_single (i j : ι) (c : ℝ) (h : σ.p j = 0) :
    ∃ X, ρ.trial σ 0 X = 2*ρ.p i * ‖ρ.overlap σ i j‖^2 * c := by
  let w := ρ.overlap σ i j
  let M := Matrix.single j i ((c:ℂ) * star w)
  refine ⟨σ.U * M * ρ.Uᴴ,?_⟩
  rw [trial_sum, mixed_surj, sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem j (mem_univ _)]
    · have hw : w * ((c:ℂ) * star w) = (c:ℂ) * ↑(‖w‖^2 : ℝ) := by
        rw [mul_left_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      simp only [M, Matrix.single_apply_same, denom,h, zero_mul,mul_zero,add_zero,sub_zero]
      change 2 * ρ.p i * (w * ((c:ℂ) * star w)).re = 2*ρ.p i * ‖w‖^2*c
      rw [hw,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
    · intro k _ ne
      simp [M,Ne.symm ne]
  · intro k _ ne
    simp [M,Ne.symm ne]

theorem covered_iff_bounded : ρ.Covered σ ↔ ∃ K : ℝ, ∀ X, ρ.trial σ 0 X ≤ K := by
  constructor
  · exact fun h => ⟨_,ρ.endpoint_trial σ h⟩
  rintro ⟨K,h⟩ i j n k
  rcases (σ.pos j).eq_or_lt with e|e
  · have p := (ρ.pos i).lt_of_ne (Ne.symm n)
    have w := norm_pos_iff.mpr k
    let A := 2*ρ.p i * ‖ρ.overlap σ i j‖^2
    have ha : 0 < A := by unfold A; positivity
    obtain ⟨X,hX⟩ := ρ.trial_single σ i j ((K+1)/A) e.symm
    rw [show 2*ρ.p i * ‖ρ.overlap σ i j‖^2 = A from rfl, mul_div_cancel₀ _ ha.ne'] at hX
    linarith [h X]
  exact e

lemma covered_self : ρ.Covered ρ := by
  intro i j n h
  have e : i = j := by
    by_contra z
    simp [overlap, z] at h
  subst j
  exact (ρ.pos i).lt_of_ne (Ne.symm n)

end Gibbs.State
