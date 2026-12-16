import Gibbs.Stretched.Volume

/-! # Qualitative insensitivity is equivalent to one successful test and to stretched decay -/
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
open Scale
open Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

theorem Stretched.qualitative (b : Stretched F) : Qualitative F := by
  obtain ⟨C,c,p,q,k⟩ := b
  intro a ε e
  obtain ⟨D,h,u⟩ := absorb_aspect p q d a
  obtain ⟨N,w⟩ := small_stretched h (half_pos q) e d
  refine ⟨N+1,fun r j H v I i m z => ?_⟩
  exact (k H v I i m r).relax le_rfl
    ((u r (by omega) _ m.card_pos (small_card z m)).trans (w r (by omega)))

theorem qualitative_iff_stretched (b : Regular F) : Qualitative F ↔ Stretched F :=
  ⟨fun q => q.stretched b, Stretched.qualitative⟩

theorem single_radius_iff (d R : ℕ) (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ F : Family d, Bounds F R J →
      (Qualitative F ↔ ∃ s ≥ N, BoundaryAt F (need d) s ε) := by
  obtain ⟨N,ε,x,y,e,k⟩ := criterion d R p
  refine ⟨N,ε,x,y,e,fun F b => ⟨fun q => q.witness _ N e,?_⟩⟩
  rintro ⟨s,j,a⟩
  obtain ⟨C,c,u,v,t⟩ := k s j
  exact Stretched.qualitative ⟨C,c,u,v,t F b a⟩

theorem Qualitative.stable_stretched (q : Qualitative F) (h : Regular F) (R' : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Stretched (perturb F R' δ) := by
  obtain ⟨R,J,b⟩ := h
  obtain ⟨N,ε,_,_,e,k⟩ := criterion d (max R R') (show 0 ≤ J+1 by linarith [b.nonneg])
  obtain ⟨r,j,a⟩ := q.witness (need d) N (show 0 < ε/4 by positivity)
  obtain ⟨C,c,x,y,u⟩ := k r j
  let T : ℝ := patchSize d (need d) r
  have hp : 0 < T := Nat.cast_pos.mpr patchSize_pos
  let η := min 1 (ε/(4*T))
  have p : 0 < η := by unfold η; positivity
  have t : η*(4*T) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have z : BoundaryAt (perturb F R' η) (need d) r ε := by
    apply (a.perturb p.le).relax
    change 2 * (η * T + ε/4) ≤ ε
    linarith
  exact ⟨η,p,C,c,x,y,u _ ((b.perturb p.le).increase (add_le_add_right (min_le_left _ _) _)) z⟩

theorem Qualitative.stable (q : Qualitative F) (h : Regular F) (R' : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Qualitative (perturb F R' δ) := by
  obtain ⟨δ,p,b⟩ := q.stable_stretched h R'
  exact ⟨δ,p,b.qualitative⟩

end Gibbs
