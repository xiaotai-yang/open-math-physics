import Gibbs.Entropy.Coordinates
import Gibbs.Quantum.Tensor

/-!
# Support on the input memory

A joint state gives no mass to any zero eigenspace of its memory marginal.
We keep all zero eigenvalues and prove this directly in two eigenbases.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Gibbs.State
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (ρ σ : State ι)
def diagOp (f : ι → ℝ) : Op ι :=
  ρ.U * diagonal (fun i => (f i:ℂ)) * ρ.Uᴴ

@[simp] lemma diagOp_one : ρ.diagOp (fun _ => 1) = 1 := by
  simp [diagOp,diagonal_one]

lemma diagOp_self (f : ι → ℝ) : (ρ.mean (ρ.diagOp f)).re = ∑ i, ρ.p i * f i := by
  rw [mean_diag]
  simp only [diagOp,Matrix.mul_assoc,star_mul_U,mul_one]
  simp only [← Matrix.mul_assoc,star_mul_U,one_mul,diagonal_apply_eq,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,Complex.ofReal_re]

lemma mixed_diagOp (f : ι → ℝ) (i j : ι) :
    ρ.mixed σ (σ.diagOp f) j i = (f j:ℂ) * star (ρ.overlap σ i j) := by
  have e : ρ.mixed σ (σ.diagOp f) =
      diagonal (fun i => (f i:ℂ)) * σ.overlap ρ := by
    simp only [mixed,diagOp,overlap,← Matrix.mul_assoc,star_mul_U,one_mul]
  rw [e,diagonal_mul,← Matrix.conjTranspose_apply]
  simp only [overlap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma diagOp_mean (f : ι → ℝ) : (ρ.mean (σ.diagOp f)).re =
    ∑ i, ∑ j, ρ.p i * ‖ρ.overlap σ i j‖ ^ 2 * f j := by
  rw [ρ.mean_re σ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mixed_diagOp, mul_left_comm,Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

lemma diagOp_prod (η : State κ) (f : ι → ℝ) (g : κ → ℝ) :
    (ρ.prod η).diagOp (fun x => f x.1 * g x.2) = ρ.diagOp f ⊗ₖ η.diagOp g := by
  simp only [prod,diagOp,conjTranspose_kronecker,mul_kronecker_mul,
    diagonal_kronecker_diagonal,Complex.ofReal_mul]

lemma diagOp_left (η : State κ) (f : ι → ℝ) :
    (ρ.prod η).diagOp (fun x => f x.1) = ρ.diagOp f ⊗ₖ (1:Op κ) := by
  simpa using ρ.diagOp_prod η f (fun _ => 1)

lemma diagOp_right (η : State κ) (f : κ → ℝ) :
    (ρ.prod η).diagOp (fun x => f x.2) = (1:Op ι) ⊗ₖ η.diagOp f := by
  simpa using ρ.diagOp_prod η (fun _ => 1) f

lemma diagOp_zero {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j)
    (h : (ρ.mean (σ.diagOp f)).re = 0) {i j : ι} (hi : ρ.p i ≠ 0)
    (hk : ρ.overlap σ i j ≠ 0) : f j = 0 := by
  rw [diagOp_mean] at h
  have nn (x y) := mul_nonneg (mul_nonneg (ρ.pos x) (sq_nonneg ‖ρ.overlap σ x y‖)) (hf y)
  have e := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg (fun y _ => nn x y))).mp h i
    (mem_univ _)
  have r := (sum_eq_zero_iff_of_nonneg (fun y _ => nn i y)).mp e j (mem_univ _)
  exact (mul_eq_zero.mp r).resolve_left (mul_ne_zero hi
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)))

theorem Marginal.covered {ω : State (ι × κ)} {η : State κ} (h : ω.Marginal η)
    {τ : State ι} (p : τ.Faithful) : ω.Covered (τ.prod η) := by
  intro i j hi hk
  apply mul_pos (p j.1)
  rcases (η.pos j.2).eq_or_lt with e|e
  · let f := fun y => if η.p y = 0 then (1:ℝ) else 0
    have b : (ω.mean ((τ.prod η).diagOp fun x => f x.2)).re = 0 := by
      rw [diagOp_right,h,diagOp_self]
      exact sum_eq_zero fun y _ => by by_cases hy : η.p y = 0 <;> simp [f,hy]
    have c : f j.2 = 0 := ω.diagOp_zero (τ.prod η) (fun _ => by unfold f; split <;> simp)
      b hi hk
    simp [f,← e] at c
  · exact e

end Gibbs.State
