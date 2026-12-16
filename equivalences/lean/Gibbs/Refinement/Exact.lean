import Gibbs.Refinement.Data
import Gibbs.Refinement.Pure

/-! # Exact preparation with a pure auxiliary output -/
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

/-- The reference is the pure canonical Gibbs purification on both copies of the data. -/
structure Exact (H : Sample d) (w : Vacuum ((Layout.data d).pair G))
    (W : Op (Block H × G.V H.sites)) : Prop where
  unit : W ∈ unitary _
  prepares : ∃ τ : State (G.V H.sites), Alignment.Pure τ ∧
    act W (w.state H.sites).mat = (reference H).mat ⊗ₖ τ.mat

theorem Track.exact_limit (h : Track H w s K U) (t : Tendsto U atTop (𝓝 Ω)) :
    Exact H w Ω := by
  have u : Ω ∈ unitary (Op (Block H × G.V H.sites)) :=
    unitary_limit t (fun n => (h.good n).range.unit)
  have q := pure_rotate (w.pure H.sites) u
  obtain ⟨τ,r,m⟩ := separate_pure (pure_purification H.target) q (h.data u t)
  refine ⟨u,τ,r,?_⟩
  rw [State.prod_mat,State.mat] at m
  erw [State.eval_conjBy] at m
  exact m

theorem Track.exists_exact (h : Track H w s K U) :
    ∃ W, Exact H w W ∧ Tendsto U atTop (𝓝 W) := by
  obtain ⟨W,_,t⟩ := h.converges
  exact ⟨W,h.exact_limit t,t⟩

end Refinement
end Gibbs
