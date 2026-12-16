import Gibbs.Front.Costs
import Gibbs.Hamiltonian.Buffer

/-! # A sum of Hermitian terms with exponential tails -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {p q : Index d} {V : Finset (Index d)} {Y : Index d → Op μ}
open scoped Classical

def total (Y : Index d → Op μ) (C : ℝ) (V : Finset (Index d)) : Op μ :=
  ∑ p ∈ V, (C:ℂ) • Y p

structure Series (Y : Index d → Op μ) (a : ℝ) (V : Finset (Index d)) : Prop where
  herm : ∀ p ∈ V, (Y p).IsHermitian
  size : ∀ p ∈ V, ‖Y p‖ ≤ exp (-(5*a)*p.2)
  far : ∀ p ∈ V, ∀ q ∈ V, ¬touches p q → Commute (Y p) (Y q)

lemma Series.real (g : Series Y a V) (C : ℝ) {U} (l : U ⊆ V) :
    (total Y C U).IsHermitian := by
  unfold total IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun p hp =>
    ((g.herm p (l hp)).smul (show IsSelfAdjoint (C:ℂ) by
      change star (C:ℂ) = (C:ℂ)
      simp)).eq

def test (Y : Index d → Op μ) (p : Index d) := ham 1 (Y p)

lemma Series.norm (g : Series Y a V) (z : p ∈ V) (A : Op μ) :
    ‖test Y p A‖ ≤ 2*exp (-(5*a)*p.2)*‖A‖ :=
  ((test Y p).le_opNorm A).trans (mul_le_mul_of_nonneg_right
    ((ham_bound (by norm_num : |(1:ℝ)| ≤ 1) _).trans
      (mul_le_mul_of_nonneg_left (g.size p z) zero_le_two)) (norm_nonneg _))

lemma variation (Y : Index d → Op μ) (T C : ℝ) (V : Finset (Index d)) (A : Op μ) :
    ham T (total Y C V) A = ∑ p ∈ V, ((T*C:ℝ):ℂ) • (test Y p A) := by
  rw [total,ham_sum,ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  simp only [test,ham_apply,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,smul_smul,
    Complex.ofReal_mul,Complex.ofReal_one,one_mul]
  rw [mul_right_comm]

end Gibbs.Front
