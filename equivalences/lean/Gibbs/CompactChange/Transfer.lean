import Gibbs.Purity.Outside

/-! # A shell controls the entire exterior without a volume factor -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {B C : Exterior H.sites S} {i : I ⊆ H.sites} {t : T ⊆ H.sites}

lemma transfer (p : prediction H B C t ε) (q : CloseOn H B C t δ)
    (u : I ⊆ S) (k : Disjoint I T) : CloseOn H B C i (δ+ε) := by
  obtain ⟨E,P,N,L,a,b,c,d,y,z,w⟩ := p
  intro X x m
  let ξ := (E.energy H.energy).gibbs
  let Y := view E.m i X
  let j := view E.m t
  have r : Signal j Y :=
    ⟨embed_hermitian _ x,(embed_norm _ _).trans m,
     fun A => (localOp_disjoint i t k X A).map (leftOp _ _)⟩
  have v := w i u k X x m
  have h := q L c d
  rw [← z,← y,← two_mul,norm_mul,Complex.norm_ofNat] at h
  change 2 * ‖ξ.mean (j P)‖ ≤ δ at h
  change ξ.mean (j P) = ξ.mean (j N) at y
  have d' := r.weight ξ b.1
  rw [← y] at d'
  have g : ‖ξ.mean (Y*j (P-N))‖ ≤ δ := by
    rw [map_sub,Matrix.mul_sub,State.mean_diff]
    exact (norm_sub_le _ _).trans (by linarith [r.weight ξ a.1])
  have f : E.value H.energy (localOp i X * localOp t (P-N)) = ξ.mean (Y*j (P-N)) :=
    congrArg ξ.mean (map_mul (leftOp H.Space (Bath E.m)) _ _)
  rw [f] at v
  exact (norm_le_norm_sub_add _ _).trans (by linarith)

end CompactChange
end Gibbs
