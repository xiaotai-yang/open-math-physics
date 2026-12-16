import Gibbs.Refinement.Limit

/-! # The vacuum test eventually covers the whole finite cube -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

open Filter Topology
variable {K : ℝ} {U : ℕ → Op (Block H × G.V H.sites)}

lemma incl_self (D : Layout d) (X : Op (D.V Λ)) :
    D.incl (Subset.refl Λ) X = X := by
  apply Remote.injective (D.incl (Subset.refl Λ))
  exact DFunLike.congr_fun (D.chain (Subset.refl Λ) (Subset.refl Λ)) X

lemma full_comparison {V : Op (D.V Λ)} {ρ : State (D.V Λ)} {v : Vacuum D}
    (u : Range D V r) (h : Sparse v (reverseState u ρ) (2*z) δ)
    (p : 0 ≤ δ) (b : Small Λ (2*z)) : Within ρ (v.post u) (4*δ) := by
  have y := Vacuum.compare u (Subset.refl Λ)
    (h.at_region hood_sub (fun _ i _ j => b _ (hood_sub i) _ (hood_sub j)))
  rw [Real.sqrt_sq p] at y
  rw [Within,← State.tests_iff]
  intro A
  simpa only [State.onAlgebra_mean,incl_self] using y.tests A

lemma take_data {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    {a : State (μ × κ)} {b : State μ} {c : State κ} (h : Within a (b.prod c) δ) :
    Within (a.onAlgebra (leftOp μ κ)) b δ := by
  rw [Within,← State.tests_iff]
  intro A
  simpa only [State.onAlgebra_mean,left_test,State.prod_mean,State.mean_one,mul_one] using
    (h.restrict (leftOp μ κ)).tests A

lemma full_data {ρ : State (D.V Λ)} {V : Op (D.V Λ × G.V Λ)}
    {v : Vacuum (D.pair G)} (u : Range (D.pair G) V r)
    (h : Sparse v (v.residual u ρ) (2*z) δ) (p : 0 ≤ δ) (b : Small Λ (2*z)) :
    Within (dataState (D := D) (G := G) (v.post u)) ρ (4*δ) := by
  exact take_data (c := (v.post u).onAlgebra (rightOp (D.V Λ) (G.V Λ)))
    (full_comparison u h p b).symm

end Refinement
end Gibbs
