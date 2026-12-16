import Gibbs.CKG.Gain

/-!
# The unique CKG loss term

W is the unnormalized square root of the Gibbs state in the energy frame.
The two equations for the drift are solved and checked entry by entry.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

variable {ι : Type*}
variable (E : ι → ℝ)

def w (i : ι) : ℂ := (exp (-E i / 2) : ℂ)
def W [DecidableEq ι] : Op ι := diagonal (w E)

@[simp] lemma star_w (i : ι) : star (w E i) = w E i := by
  simp only [w, Complex.star_def, Complex.conj_ofReal]
lemma w_sum_ne (i j : ι) : w E i + w E j ≠ 0 := by
  rw [w, w, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma w_square (i : ι) : w E i * w E i = (exp (-E i) : ℂ) := by
  rw [w, ← Complex.ofReal_mul, ← exp_add, add_halves]

variable [Fintype ι] [DecidableEq ι] (P : Op ι)

def drift : Op ι := Matrix.of fun i j => mass E P i j * w E i / (w E i + w E j)

lemma drift_apply (i j : ι) :
    drift E P i j = mass E P i j * w E i / (w E i + w E j) := rfl

lemma drift_star (i j : ι) :
    (drift E P)ᴴ i j = mass E P i j * w E j / (w E i + w E j) := by
  rw [conjTranspose_apply, drift_apply, star_div₀, StarMul.star_mul, star_add,
    star_w, star_w, (mass_hermitian E P).apply, add_comm, mul_comm]

lemma drift_mass : drift E P + (drift E P)ᴴ = mass E P := by
  ext i j : 1
  rw [add_apply, drift_apply, drift_star, ← add_div, ← mul_add,
    mul_div_cancel_right₀ _ (w_sum_ne E i j)]

lemma drift_balance : drift E P * W E = W E * (drift E P)ᴴ := by
  ext i j : 1
  rw [W, mul_diagonal, diagonal_mul, drift_apply, drift_star]
  ring

lemma drift_unique (B : Op ι) (h : B + Bᴴ = mass E P) (k : B * W E = W E * Bᴴ) :
    B = drift E P := by
  ext i j : 1
  have a := congrArg (fun A : Op ι => A i j) k
  simp only [W, mul_diagonal, diagonal_mul] at a
  rw [drift_apply, eq_div_iff (w_sum_ne E i j), ← h, add_apply, mul_add, a]
  ring

/-- One seed of the exact observable generator, written in the energy frame. -/
def seed : Generator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => gain E P A - (drift E P)ᴴ * A - A * drift E P
      map_add' := by
        intro A B
        rw [gain_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := by
        intro z A
        rw [gain_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub, smul_sub] }

lemma seed_apply (A : Op ι) :
    seed E P A = gain E P A - (drift E P)ᴴ * A - A * drift E P := rfl

@[simp] theorem seed_unital : seed E P 1 = 0 := by
  rw [seed_apply, mul_one, one_mul, ← mass, ← drift_mass, add_sub_cancel_right, sub_self]

end Gibbs.CKG
