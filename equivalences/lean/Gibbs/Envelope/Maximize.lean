import Gibbs.Envelope.Trace

/-! # Maximizing trace constructs a positive fixed point without an inverse -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}

structure Small (Φ : Op μ →L[ℂ] Op μ) : Prop where
  pos : ∀ X, 0 ≤ X → 0 ≤ Φ X
  half : ∀ X, 0 ≤ X → mass (Φ X) ≤ mass X / 2

def admissible (Φ : Op μ →L[ℂ] Op μ) (K : Op μ) :=
  {X : Op μ | 0 ≤ X ∧ X ≤ K + Φ X}

omit [DecidableEq μ] in
lemma Small.bound (h : Small Φ) (k : X ∈ admissible Φ K) : mass X ≤ 2*mass K := by
  have u := nonneg (sub_nonneg.mpr k.2)
  rw [sub,add] at u
  linarith only [u,h.half X k.1]

local instance : CStarAlgebra (Op μ) where

lemma Small.compact (h : Small Φ) (K : Op μ) : IsCompact (admissible Φ K) := by
  refine (isCompact_closedBall (0 : Op μ) (2*mass K)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_id (continuous_const.add Φ.continuous))
  intro X k
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_bound k.1).trans (h.bound k)

theorem fixed (h : Small Φ) (k : 0 ≤ K) :
    ∃ G, 0 ≤ G ∧ G = K+Φ G ∧ mass G ≤ 2*mass K := by
  have v : 0 ∈ admissible Φ K := ⟨le_rfl,by rwa [map_zero,add_zero]⟩
  obtain ⟨G,u,g⟩ := (h.compact K).exists_isMaxOn ⟨0,v⟩ mass_cont.continuousOn
  refine ⟨G,u.1,?_,h.bound u⟩
  apply (eq_of_mass u.2 ?_).symm
  have e := h.pos _ (sub_nonneg.mpr u.2)
  rw [map_sub,sub_nonneg] at e
  exact g ⟨u.1.trans u.2,add_le_add le_rfl e⟩

end Gibbs.Envelope
