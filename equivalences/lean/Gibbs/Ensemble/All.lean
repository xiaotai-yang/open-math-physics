import Gibbs.Ensemble.Product

/-! # One inequality for all sites and all column partners -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {E : ι → Generator μ} {ρ : State μ}

omit [DecidableEq ι] [DecidableEq ξ] in
theorem all (v : ρ.mat = Y*Yᴴ) (p : ρ.mat.PosDef)
    (k : ∀ i, Reset (E i)) (c : ∀ i j, Commute (E i) (E j))
    (D : ι → Op μ) (N : ι → Op κ) (e : ∀ i, ρ.mat ≤ D i) (h : ∀ i, Yᴴ*Y ≤ N i)
    (a : ι → ξ → ℝ) (l : ∀ i j, 0 ≤ a i j) (m : ∀ i, ∑ j, a i j = 1)
    (U : ι → ξ → Op μ) (V : ι → ξ → Op κ)
    (u : ∀ i j, U i j ∈ unitary _) (w : ∀ i j, V i j ∈ unitary _)
    {σ₀ : State μ} (fixed : ∀ i, Push (E i) σ₀ σ₀)
    (only : ∀ X, (∀ i, E i X = X) → σ₀.mean X = ρ.mean X)
    (b : ∀ i σ, Push (E i) ρ σ → σ.mat = average (a i) fun j => U i j * ρ.mat * (U i j)ᴴ) :
    ρ.entropy σ₀ ≤
      ∑ i, price (D i) (N i) Y (a i) (U i) (V i) := by
  obtain ⟨P,r⟩ := product k c univ
  choose τ g using fun i => (k i).output ρ
  obtain ⟨σ,f,z⟩ := r.loss ρ τ g
  have a := r.stationary σ₀ (fun i _ => fixed i)
  have o : Push P ρ σ₀ := by
    intro X
    rw [a X]
    apply only
    intro i
    rw [←ContinuousLinearMap.mul_apply,(r.comm i).symm.eq,r.fixes i (mem_univ _)]
  rw [State.entropy_congr (ρ:=ρ) (σ:=ρ) rfl (o.unique f),r.valid.loss f]
  exact z.trans (sum_le_sum fun i _ =>
    twirl v p (e i) (h i) (u i) (w i) (l i) (m i) (b i _ (g i)))

end Gibbs.Ensemble
