import Magnets.Second.Data

/-! # Uniform error for a quadratic interaction through one pair of spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Second
open Dress

def physical (P V : Op μ) (δ a : ℝ) :=
  (↑(a^2):ℂ) • ((1-P) + (δ:ℂ) • V)

def fine (P : Op μ) (a : ℝ) := (↑(a^2):ℂ) • (1-P)

def error (P V B : Op μ) (δ a : ℝ) :=
  turn (rot P V δ) (physical P V δ a) - fine P a - B

def cost (m δ a : ℝ) := budget (limit m) δ a + limit m * δ

lemma cost_nn (h : 0 ≤ m) (u : 0 ≤ δ) (x : 0 ≤ a) : 0 ≤ cost m δ a :=
  add_nonneg (budget_nn x u (limit_pos h).le) (mul_nonneg (limit_pos h).le u)

lemma expand (P V B : Op μ) (e : a*δ=1) :
    error P V B δ a =
      (↑(a^2):ℂ) • residual (rot P V δ) (1-P) V 0 B (V*V*V) δ +
      (δ:ℂ) • (V*V*V) := by
  have t : (↑(a^2):ℂ) * (δ:ℂ)^2 = 1 := by
    rw [Complex.ofReal_pow,←mul_pow,←Complex.ofReal_mul,e,Complex.ofReal_one,one_pow]
  have s : (↑(a^2):ℂ) * (δ:ℂ)^3 = δ := by
    rw [pow_succ (δ:ℂ) 2,←mul_assoc,t,one_mul]
  rw [error,physical,map_smul,fine,Dress.residual,series,smul_zero,add_zero,target,smul_sub,
    smul_sub,smul_add,smul_smul,smul_smul,t,s,one_smul]
  simp only [smul_sub]
  abel

theorem Data.estimate [Nonempty μ] (p : Data P V B m) (u : 0 ≤ δ) (v : δ ≤ 1)
    (x : 0 < a) (e : a*δ=1) : Relative (fine P a) (error P V B δ a) (cost m δ a) := by
  rw [expand _ _ _ e]
  have g := p.size u v
  have k : ‖(δ:ℂ) • (V*V*V)‖ ≤ limit m * δ := by
    rw [norm_scale u,mul_comm]
    exact mul_le_mul_of_nonneg_right g.c u
  exact (Dress.estimate p.algebra g p.gap x).add (relative_norm (p.gap.raise x).nn k)

end Second
end Chiral
end Magnets
