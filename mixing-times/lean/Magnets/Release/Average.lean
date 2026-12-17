import Magnets.Release.Sweep

/-! # Covariance averages exactly if one marginal is preserved -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

lemma Outcome.centered (h : Outcome s ρ p i σ) (g : Supported T G) (u : i.val ∉ T)
    (e : covariance ρ (p.test i) G = 0) (A : Op (Bits Λ)) :
    (prob ρ (p.test i):ℂ) * covariance σ A G =
    (prob ρ (p.test i):ℂ) * σ.mean (A*G) -
    (prob ρ (p.test i):ℂ) * σ.mean A * ρ.mean G := by
  have k := h.mean G (p.commutes g u)
  rw [covariance,sub_eq_zero,← prob_cast ρ (p.proj i).herm] at e
  rw [covariance,mul_sub,mul_left_comm _ (σ.mean A),k,e]
  ring

lemma Split.cov (h : Split s ρ p i σ τ) (a : Supported S A) (g : Supported T G)
    (u : i.val ∉ S) (v : i.val ∉ T) (e : covariance ρ (p.test i) G = 0) :
    (prob ρ (p.test i):ℂ) * covariance σ A G +
      (prob ρ (p.flip.test i):ℂ) * covariance τ A G = covariance ρ A G := by
  have k := h.average (a.product g) (by simpa [u] using v)
  rw [h.yes.centered g v e,h.no.centered g v (by rw [flipped_cov,e,neg_zero]),
    covariance,← h.average a u,← k]
  ring

lemma Split.inherit (h : Split s ρ p i σ τ) (a : Supported S A) (g : Supported T G)
    (u : i.val ∉ S) (v : i.val ∉ T) (e : covariance ρ (p.test i) G = 0)
    (k : 0 < prob ρ (p.test i) → ‖covariance σ A G‖ ≤ 4*(t+Lee.cost s σ S T c d/t))
    (l : 0 < prob ρ (p.flip.test i) → ‖covariance τ A G‖ ≤ 4*(t+Lee.cost s τ S T c d/t)) :
    ‖covariance ρ A G‖ ≤ 4*(t+Lee.cost s ρ S T c d/t) := by
  have f := prob_pos ρ (p.proj i)
  have r := prob_pos ρ (p.flip.proj i)
  rw [← h.cov a g u v e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg f,abs_of_nonneg r]
  apply (split_le f r k l).trans
  rw [← h.cost u v]
  apply le_of_eq
  linear_combination 4*t*(p.prob_sum i ρ)

end Magnets.Lee
