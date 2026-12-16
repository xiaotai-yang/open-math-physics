import Gibbs.Refinement.Tail

/-! # The finite-volume unitaries converge in operator norm -/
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

lemma Track.diff (h : Track H w s K U) (n : ℕ) :
    dist (U (n+1)) (U n) ≤ H.sites.card * (2*size d) * rate K n := by
  obtain ⟨V,⟨b,y⟩,t⟩ := h.step n
  have un : U n ∈ unitary _ := (h.good n).range.unit
  rw [dist_eq_norm,t,show U n*V-U n = U n*(V-1) by rw [Matrix.mul_sub,mul_one],
    CStarRing.norm_mem_unitary_mul _ un]
  apply y.total.trans
  rw [mul_assoc _ (2*size d),mul_assoc 2]
  have j := size_pos d
  have a := rate_pos h.pos n
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity)

lemma unitary_limit {μ : Type} [Fintype μ] [DecidableEq μ] {f : ℕ → Op μ} {V : Op μ}
    (t : Tendsto f atTop (𝓝 V)) (b : ∀ n, f n ∈ unitary _) : V ∈ unitary _ := by
  refine ⟨tendsto_nhds_unique (t.star.mul t) ?_,tendsto_nhds_unique (t.mul t.star) ?_⟩
  · exact tendsto_const_nhds.congr (fun n => (b n).1.symm)
  · exact tendsto_const_nhds.congr (fun n => (b n).2.symm)

theorem Track.converges (h : Track H w s K U) :
    ∃ W, W ∈ unitary _ ∧ Tendsto U atTop (𝓝 W) := by
  have y := size_pos d
  obtain ⟨W,t⟩ := cauchySeq_tendsto_of_complete
    (summable_changes h.pos (by positivity) h.diff)
  exact ⟨W,unitary_limit t (fun n => (h.good n).range.unit),t⟩

end Refinement
end Gibbs
