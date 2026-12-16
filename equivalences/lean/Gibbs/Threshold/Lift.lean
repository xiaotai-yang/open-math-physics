import Gibbs.Threshold.Expect

/-! # Uniform matrix estimates for the polynomial cutoff -/
noncomputable section
open Polynomial Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Threshold
open Rotation Detector CkgGap
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y P : Op μ} {D : Energy μ}
  {ρ : State μ} {f g' : μ → ℝ}

structure Estimate (a δ : ℝ) (p : ℝ[X]) (A : Op μ) : Prop where
  bounded : ‖act p A‖ ≤ 1
  top : ∀ ρ, wt ρ A ≤ 2*a + wt ρ (act p A)
  gain : ∀ ρ, wt ρ (act p A) ≤ (2/a) * wt ρ A
  tight : ∀ ρ, amp ρ (center a A * act (derivative p) A)^2 ≤
    (a/100)^2 * amp ρ (act (derivative p) A)^2 + δ^2

lemma spectral (h : Cut a δ p) (u : 0 < a) (v : a ≤ 1/4)
    (D : Energy μ) (j : ∀ i, D.E i ∈ Set.Icc (0:ℝ) 1) : Estimate a δ p D.mat := by
  constructor
  · rw [←D.toBasis_norm,diagonalize,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    obtain ⟨l,m⟩ := h.range (j i)
    exact (Complex.norm_of_nonneg l).le.trans m
  · intro ρ
    rw [expect ρ D.toBasis_mat,expect ρ (diagonalize p D)]
    calc
      _ ≤ ∑ i, prob D ρ i * (2*a+p.eval (D.E i)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.top u (j i)) (prob_nonneg _ _ _)
      _ = _ := by simp only [mul_add,sum_add_distrib,←Finset.sum_mul,prob_sum,one_mul]
  · intro ρ
    rw [expect ρ (diagonalize p D),expect ρ D.toBasis_mat,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (2/a)]
    exact mul_le_mul_of_nonneg_left (h.gain u v (j i)) (prob_nonneg _ _ _)
  intro ρ
  rw [weighted,squared ρ (diagonalize _ D)]
  calc
    _ ≤ ∑ i, prob D ρ i * ((a/100)^2*((derivative p).eval (D.E i))^2 + δ^2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.tight u v (j i)) (prob_nonneg _ _ _)
    _ = _ := by
      simp only [mul_add,sum_add_distrib,←Finset.sum_mul,prob_sum,one_mul]
      rw [Finset.mul_sum]
      exact congrArg (· + δ^2) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma Cut.lift (h : Cut a δ p) (u : 0 < a) (v : a ≤ 1/4)
    (b : A.PosSemidef) (c : ‖A‖ ≤ 1) : Estimate a δ p A := by
  let D := Energy.ofHermitian A b.isHermitian
  have e : D.mat = A := Energy.ofHermitian_mat _ _
  rw [←e] at b c ⊢
  exact spectral h u v D (spectrum b c)

end Gibbs.Threshold
