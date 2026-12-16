import Gibbs.Transport.Expansion

/-! # A single product test from interior accuracy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
def Precise (j : I ⊆ H.sites) (ρ : State H.Space)
    (T : Generator (Bits I)) (U : Region d) (δ : ℝ) : Prop :=
  ∀ A : Op (Bits I), Supported U A → A.IsHermitian → ‖A‖ ≤ 1 →
    m (Marginals.sub ρ j).mat (T A - A) (T A - A) ≤ δ^2

lemma Moves.signal (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful)
    (z : 0 ≤ δ) (q : Precise (H := H) j ρ T U δ) {P B : Op H.Space}
    (x : Letter X P) (i : X ⊆ I) (w : X ⊆ U)
    (v : B.IsHermitian) (k : ‖B‖ ≤ 1) (c : ∀ Y, Commute B (localOp j Y)) :
    (σ.mean (P*B)).re - (ρ.mean (P*B)).re ≤ δ := by
  obtain ⟨A,r⟩ := Central.support x.supp (i.trans j)
  have f : P = localOp j (localOp i A) := by rw [localOp_trans,r]
  have b : (localOp (i.trans j) A).IsHermitian := r.symm ▸ x.herm
  have y := embed_hermitian (localOp i) (hermitian_of _ b)
  have l := (embed_norm (localOp i) A).trans ((norm_of _ b).trans
    (r.symm ▸ (CStarRing.norm_of_mem_unitary x.word.unitary).le))
  have u := q _ ((Supported.of_local i A).weaken w) y l
  have s := (spectator (localOp j) (Flux.faithful (State.onAlgebra_faithful a _))
    v k c (T (localOp i A) - localOp i A)).trans u
  rw [map_sub,Matrix.mul_sub,State.mean_diff,Complex.sub_re,
    (c _).eq,(c _).eq] at s
  rw [f,p.test _ _ c]
  exact le_of_sq_le_sq s z

end Gibbs.Transport
