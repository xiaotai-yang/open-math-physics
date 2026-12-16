import Gibbs.Refinement.Continuous

/-! # The limit prepares the exact canonical purification on the data register -/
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

lemma eventual_whole (H : Sample d) (p : 0 < s) :
    ∀ᶠ n : ℕ in atTop, Small H.sites (2*pitch d (zoom d^n*s)) := by
  obtain ⟨x,m,y⟩ := H.cube
  apply (eventually_ge_atTop m).mono
  intro n i
  rw [y]
  have j : n ≤ zoom d^n*s := le_trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (zoom_two d) n)) (Nat.le_mul_of_pos_right _ p)
  have k := margin d (zoom d^n*s)
  exact fun _ a _ b => (cube_small x m _ a _ b).mono (by unfold pitch; omega)

theorem Track.data (h : Track H w s K U) (u : Ω ∈ unitary (Op (Block H × G.V H.sites)))
    (t : Tendsto U atTop (𝓝 Ω)) :
    Within (((w.state H.sites).conjBy u).onAlgebra
      (leftOp (Block H) (G.V H.sites))) (reference H) 0 := by
  apply within_of
  intro A
  rw [State.onAlgebra_mean, state_mean]
  apply mean_exact (K := K) (b := ‖A‖) t
  apply (eventual_whole H h.start).mono
  intro n y
  have g := h.good n
  have a := (full_data g.range g.sparse (rate_pos h.pos n).le y).tests A
  rw [dataState,State.onAlgebra_mean,Vacuum.post] at a
  erw [state_mean] at a
  exact a

end Refinement
end Gibbs
