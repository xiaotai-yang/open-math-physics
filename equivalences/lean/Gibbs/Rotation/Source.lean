import Gibbs.Rotation.Local

/-! # Make one anti-Hermitian generator from each wide-box marginal -/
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
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

def source (v : Vacuum D) (ρ : State (D.V Λ)) (w : W ⊆ Λ) (T X : Region d) :=
  generator (ρ.onAlgebra (D.incl w)) (v.state W) (pick v W W T X)

lemma source_norm (v : Vacuum D) (ρ : State (D.V Λ)) (w : W ⊆ Λ) (T X : Region d) :
    ‖source v ρ w T X‖ ≤ 2 * sqrt (wt ρ (miss v Λ X)) := by
  apply (generator_norm _ (v.pure _) (pick_proj _ _ _ _ _)).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply sqrt_le_sqrt
  rw [wt,State.onAlgebra_mean,pick_embed]
  exact wt_under ρ (pick_proj _ _ _ _ _) (miss_proj _ _ _) (pick_hit _ _ _ _ inter_subset_right)

def field (v : Vacuum D) (ρ : State (D.V Λ)) (z : ℕ) (past : Site d → Region d) (p : Site d) :=
  D.incl (wide_sub : wide Λ z p ⊆ Λ)
    (source v ρ wide_sub (past p) (box Λ z p))

lemma source_ready (v : Vacuum D) (ρ : State (D.V Λ)) (past : Site d → Region d)
    (q : 0 ≤ δ) (u : ∀ p ∈ Λ.image (index z), wt ρ (miss v Λ (box Λ z p)) ≤ δ^2) :
    Available D Λ z (field v ρ z past) (2*δ) := by
  intro p t
  refine ⟨source v ρ (wide_sub : wide Λ z p ⊆ Λ) (past p) (box Λ z p),rfl,
    generator_skew _ _ _,(source_norm _ _ _ _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((sqrt_le_sqrt (u p t)).trans_eq (sqrt_sq q)) zero_le_two

lemma gen_mean {μ : Type} [Fintype μ] [DecidableEq μ] {ω : State μ}
    {Q : Op μ} (ρ : State μ) (p : Alignment.Pure ω) (q : Projection Q)
    (t : Q*ω.mat = 0) (A : Op μ) :
    ω.mean (A * generator ρ ω Q) = ρ.mean (ω.mat * A * Q) := by
  rw [generator,Matrix.mul_sub,State.mean_diff,column_hit ρ p,column_back ρ ω q,
    sub_eq_self,State.mean,trace_mul_comm]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,t,mul_zero,mul_zero,trace_zero]

end Rotation
end Gibbs
