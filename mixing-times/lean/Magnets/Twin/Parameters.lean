import Magnets.Twin.Cut

/-! # Choice of strip and a volume-independent exponent -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open Gibbs.Exchange
variable {E : Finset (Edge d)} {e : Edge d} {w : Coupling d} {h : ℝ}

variable {n m : ℕ}

lemma pick_step (p : 0 < a) :
    ∃ (n : ℕ) (s : ℝ), 1 ≤ n ∧ (n:ℝ)*s = 1/2 ∧ 4*|s| ≤ 1/2 ∧ |s| ≤ a := by
  obtain ⟨n,h⟩ := exists_nat_ge (max 4 (1/a))
  have u := le_trans (le_max_left _ _) h
  have v := le_trans (le_max_right _ _) h
  have k : 0 < (n:ℝ) := by linarith
  refine ⟨n,1/2 / n,by exact_mod_cast (show (1:ℝ) ≤ n by linarith),by field_simp,?_,?_⟩
  · rw [abs_of_pos (by positivity : (0:ℝ) < 1/2/n),←mul_div_assoc,div_le_iff₀ k]
    linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 1/2/n),div_le_iff₀ k]
  linarith [(div_le_iff₀ p).mp v]

lemma scale_low (n m : ℕ) (b : ℝ) : b ≤ sizeCost n m b := by
  unfold sizeCost
  have h := log_nonneg (show 1 ≤ (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m])
  linarith [overhead_large n]

def price (n : ℕ) (q J : ℝ) := 2 * exponent n (fee q) * (Wave.overhead n + 48*J)

lemma price_pos (n : ℕ) (a : 0 < x) (p : 0 ≤ J) : 0 < price n x J := by
  have h : 0 < Wave.overhead n := by linarith [overhead_large n]
  have f := fee_pos a
  unfold price exponent
  positivity

lemma price_bound (n m : ℕ) (a : 0 < x) (p : 0 ≤ J) (u : 0 ≤ b) :
    exp (-price n x J * (1+log (2+(m:ℝ))+b)) ≤
      exp (-2 * exponent n (fee x) * sizeCost n m (b*(48*J))) := by
  have k : 0 ≤ log (2+(m:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have g : 1 ≤ Wave.overhead n := by linarith [overhead_large n]
  have e : sizeCost n m (b*(48*J)) ≤ (Wave.overhead n+48*J) * (1+log (2+(m:ℝ))+b) := by
    rw [sizeCost,add_comm (m:ℝ)]
    nlinarith [mul_nonneg u (zero_le_one.trans g), mul_nonneg k p]
  have l : 0 ≤ 2 * exponent n (fee x) := by
    have h := fee_pos a
    unfold exponent
    positivity
  apply exp_le_exp.mpr
  unfold price
  linarith only [mul_le_mul_of_nonneg_left e l]

end Magnets.Twin
