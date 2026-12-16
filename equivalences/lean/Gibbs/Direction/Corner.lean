import Gibbs.Direction.Travel

/-! # Removing a pure register on the right -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Refinement Contract Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {C : ℝ} {G : Layout d} {I : Region d} {i : I ⊆ Λ} {W U V : Op (D.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] {τ : State κ}


def release (μ : Type) [Fintype μ] [DecidableEq μ] (h : Alignment.Pure τ) :
    Op (μ × κ) →ₗ[ℂ] Op μ :=
  (Contract.take h).comp (renameOp (Equiv.prodComm κ μ)).toLinearMap

lemma release_bound (h : Alignment.Pure τ) (A : Op (μ × κ)) :
    ‖release μ h A‖ ≤ ‖A‖ :=
  (Contract.bound h (renameOp (Equiv.prodComm κ μ) A)).trans
    (embed_norm (renameOp (Equiv.prodComm κ μ)) A)

lemma simple (h : Alignment.Pure τ) (A : Op μ) (B : Op κ) :
    release μ h (A ⊗ₖ B) = τ.mean B • A := by
  change Contract.take h (renameOp (Equiv.prodComm κ μ) _) = _
  rw [swap_tensor,Contract.tensor]

lemma apply (h : Alignment.Pure τ) (A : Op (μ × κ)) (B : Op μ) :
    release μ h (A * (B ⊗ₖ τ.mat)) = release μ h A * B := by
  change Contract.take h (renameOp (Equiv.prodComm κ μ) _) = _
  rw [map_mul,swap_tensor,Contract.input]
  rfl

variable {σ : State (G.V Λ)} {L : Op (D.V Λ × G.V Λ)}

lemma supported (h : Alignment.Pure σ) (l : Local (D.pair G) i L) :
    Local D i (release _ h L) := by
  obtain ⟨U,v⟩ := l
  have g : tensorOp (D.incl i) (G.incl i) U = L := v
  rw [←g]
  clear g v
  change Op (D.V I × G.V I) at U
  induction U using tensor_induction with
  | zero => rw [map_zero,map_zero];exact Local.zero _ _
  | add U V a b => rw [map_add,map_add];exact a.add b
  | tensor A B =>
    rw [tensor_test,simple]
    exact Shell.scale (Local.at _ _ _) _

lemma preserves (h : Alignment.Pure σ) (l : Tiny (D.pair G) x p a L) :
    Tiny D x p a (release _ h L) := by
  refine ⟨(release_bound h L).trans l.1,fun n i => ?_⟩
  obtain ⟨U,g,k⟩ := l.2 n i
  refine ⟨release _ h U,supported h g,?_⟩
  rw [←map_sub]
  exact (mul_le_mul_of_nonneg_right (release_bound h _) (by positivity : 0 ≤ (n:ℝ)^p)).trans k

end Gibbs.Direction
