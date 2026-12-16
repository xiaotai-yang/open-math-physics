import Gibbs.Fourier.Loss

/-!
# Energy multipliers preserve commutants

If C commutes with H, its only nonzero entries in an energy frame join
equal energies. An arbitrary scalar function of the energy difference can
therefore be pulled through left and right multiplication by C.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG.Modes

variable {ι : Type*}

def filterSum (X : Modes ι) (w : ℝ → ℂ) := ∑ i, w (X.ν i) • X.part i

variable [Fintype ι]

def Respects (X : Modes ι) (C : Op ι) :=
  ∀ w, Commute C (X.filterSum w)

lemma Respects.starred {X : Modes ι} {C : Op ι} (p : X.Respects Cᴴ) (w : ℝ → ℂ) :
    Commute C (∑ i, w (X.ν i) • (X.part i)ᴴ) := by
  have h : Commute C ((X.filterSum (fun v => star (w v)))ᴴ) :=
    Commute.star_right (p _)
  simp only [filterSum, conjTranspose_sum, conjTranspose_smul, star_star] at h
  exact h

end Gibbs.CKG.Modes

namespace Gibbs.Energy
open CKG.Modes
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Energy ι) {P C : Op ι}

lemma filtered_entry (P : Op ι) (w : ℝ → ℂ) (i j : ι) :
    D.toBasis ((D.modes P).filterSum w) i j = w (D.E i - D.E j) * D.toBasis P i j := by
  rw [filterSum, toBasis_sum, Matrix.sum_apply]
  change (∑ x : ι × ι, D.toBasis
    (w (D.E x.1 - D.E x.2) • D.fromBasis (Matrix.single x.1 x.2 (D.toBasis P x.1 x.2))) i j) = _
  simp only [toBasis_smul, to_from, Matrix.smul_single, Matrix.single_apply,
    Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq', smul_eq_mul]

lemma energy_match (h : Commute C D.mat) (i j : ι) (e : D.toBasis C i j ≠ 0) :
    D.E i = D.E j := by
  have k := congrArg D.toBasis h.eq
  rw [toBasis_mul, toBasis_mul, toBasis_mat] at k
  have q := congrArg (fun M : Op ι => M i j) k
  dsimp only at q
  rw [mul_diagonal, diagonal_mul, mul_comm] at q
  exact Complex.ofReal_injective (mul_right_cancel₀ e q.symm)

lemma respects (h : Commute C D.mat) (k : Commute C P) : (D.modes P).Respects C := by
  intro w
  show C * _ = _ * C
  apply D.toBasis_injective
  ext i j : 1
  have u := congrArg D.toBasis k.eq
  rw [toBasis_mul, toBasis_mul] at u
  rw [toBasis_mul, toBasis_mul]
  calc
    _ = w (D.E i - D.E j) * (D.toBasis C * D.toBasis P) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [filtered_entry]
      by_cases e : D.toBasis C i a = 0
      · simp [e]
      rw [D.energy_match h i a e, mul_left_comm]
    _ = _ := by
      rw [u, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [filtered_entry]
      by_cases e : D.toBasis C a j = 0
      · simp [e]
      rw [D.energy_match h a j e, mul_assoc]

lemma respects_star (h : Commute C D.mat) (k : Commute C P) (hp : P.IsHermitian) :
    (D.modes P).Respects Cᴴ := by
  have a := h.star_star
  have b := k.star_star
  rw [star_eq_conjTranspose, star_eq_conjTranspose, D.hermitian.eq] at a
  rw [star_eq_conjTranspose, star_eq_conjTranspose, hp.eq] at b
  exact D.respects a b

end Gibbs.Energy
