import Gibbs.Flux.Single

/-! # Frequency and skew contributions for the full physical entropy production -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open FirstOrder
variable {d : ℕ} {H₀ : Sample d} {ρ : State (H₀.Space × κ)} {τ : State κ} {ν : Type}
  [Fintype ν] [DecidableEq ν] {P : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}

theorem total (v : ρ.mat = P*Pᴴ) (p : ρ.Faithful) (q : τ.Faithful) :
    Production.rate (amplify H₀.sampler κ) (H₀.target.prod τ) ρ =
      2 * ((∑ i, ∫ u, localRate H₀ P (onsite H₀.sites i) u) +
        ∑ i, rotation H₀ P (onsite H₀.sites i)) := by
  have z : Production.rate (amplify H₀.sampler κ) (H₀.target.prod τ) ρ =
      ∑ i, Production.rate (amplify (CKG.single H₀.energy (onsite H₀.sites i)) κ)
        (H₀.target.prod τ) ρ := by
    simp only [Sample.sampler,CKG.generator,amplify_sum,Production.rate,
      ContinuousLinearMap.sum_apply,Parent.mean_sum,Complex.re_sum,Finset.sum_neg_distrib]
  rw [z,←Finset.sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun i _ => (single v p q (onsite_hermitian _ i)).2


end Gibbs.Flux
