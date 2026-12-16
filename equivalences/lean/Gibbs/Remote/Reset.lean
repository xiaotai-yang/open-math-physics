import Gibbs.Recovery.Canonical
import Gibbs.Quantum.Columns

/-!
# Replacing the state on a tensor factor

This channel is defined for any subsystem inclusion. The other systems
may have arbitrary dimension. No lower bound on an eigenvalue is used.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (e : Op ι →⋆ₐ[ℂ] Op μ) (σ : State ι)

def element (p : ι × ι) : Op ι := σ.eval Real.sqrt * Matrix.single p.1 p.2 1

def reset (B : Op μ) :=
  ∑ p : ι × ι, (e (element σ p))ᴴ * B * e (element σ p)

lemma units_sum (X : Op ι) :
    (∑ i : ι, ∑ j : ι, Matrix.single j i 1 * X * Matrix.single i j 1) =
    X.trace • (1 : Op ι) := by
  rw [trace, Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  rw [show (1 : Op ι) = ∑ j : ι, Matrix.single j j 1 from Matrix.sum_single_one.symm,
    Finset.smul_sum]
  exact sum_congr rfl fun j _ => by simp [Matrix.single_mul_mul_single,Matrix.smul_single]

lemma element_test (X : Op ι) :
    (∑ p, (element σ p)ᴴ * X * element σ p) = σ.mean X • (1 : Op ι) := by
  have a (i j : ι) : (element σ (i,j))ᴴ * X * element σ (i,j) =
      Matrix.single j i 1 * (σ.eval Real.sqrt * X * σ.eval Real.sqrt) * Matrix.single i j 1 := by
    simp only [element,conjTranspose_mul,conjTranspose_single,star_one,σ.sqrt_hermitian.eq,
      Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [a]
  rw [units_sum,trace_mul_comm,← Matrix.mul_assoc,σ.sqrt_square]
  rfl

lemma reset_test (X : Op ι) : reset e σ (e X) = σ.mean X • (1 : Op μ) := by
  simp only [reset,← embed_star,← map_mul,← map_sum,element_test,map_smul,map_one]

lemma reset_one : reset e σ 1 = 1 := by
  simpa using reset_test e σ 1

lemma reset_right {Y : Op μ} (h : ∀ X, Commute Y (e X)) (B : Op μ) :
    reset e σ (B*Y) = reset e σ B * Y := by
  rw [reset,reset,Finset.sum_mul]
  exact sum_congr rfl fun p _ => by
    simp only [Matrix.mul_assoc,(h (element σ p)).eq]

lemma reset_product (X : Op ι) {Y : Op μ} (h : ∀ B, Commute Y (e B)) :
    reset e σ (e X * Y) = σ.mean X • Y := by
  rw [reset_right e σ h,reset_test,Matrix.smul_mul,one_mul]

lemma reset_norm [Nonempty μ] (A : Op μ) : ‖reset e σ A‖ ≤ ‖A‖ := by
  let F := fun p => e (element σ p)
  have h : ‖column F‖^2 ≤ 1 := by
    have a := reset_one e σ
    simp only [reset,mul_one] at a
    rw [column_norm]
    unfold F
    rw [a]
    exact norm_one.le
  calc
    _ ≤ ‖column F‖ * ‖A‖ * ‖column F‖ := column_cauchy F F A
    _ = ‖column F‖^2 * ‖A‖ := by ring
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) h

lemma reset_sum {α : Type*} {s : Finset α} (B : α → Op μ) :
    reset e σ (∑ i ∈ s, B i) = ∑ i ∈ s, reset e σ (B i) := by
  simp only [reset,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

end Remote
end Gibbs
