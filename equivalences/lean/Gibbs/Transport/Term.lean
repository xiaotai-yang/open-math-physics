import Gibbs.Transport.SignalNorm

/-! # The cost of one term on a piece with accurate test values -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
lemma Moves.term (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful)
    (z : 0 ≤ δ) (q : Precise (H := H) j ρ T U δ)
    (h : X ∈ supports H.sites) (k : Small X R) (w : X ∩ I ⊆ U) :
    (σ.mean (term H.sites H.D X)).re - (ρ.mean (term H.sites H.D X)).re ≤
      piecesPerTerm d R * δ * ‖H.D X‖ := by
  obtain ⟨n,b⟩ := mem_supports.mp h
  rw [term_eq b]
  obtain ⟨P,B,f,l,e⟩ := expansion j (Supported.of_local b (H.D X)) (embed_hermitian _ (H.herm _ h))
  rw [e,sum_mean,sum_mean,Complex.re_sum,Complex.re_sum,←sum_sub_distrib]
  have r : ((4 ^ (X ∩ I).card : ℕ) : ℝ) ≤ piecesPerTerm d R := by
    rw [piecesPerTerm,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_card inter_subset_left).trans (small_card k n))
  calc
    _ ≤ ∑ _i : Fin (4^(X ∩ I).card), δ * ‖H.D X‖ := by
      refine sum_le_sum fun i _ => ?_
      exact (p.product a z q (f i) inter_subset_right w (l i).1 (l i).2.2).trans
        (mul_le_mul_of_nonneg_left ((l i).2.1.trans (localOp_norm b _)) z)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r z) (norm_nonneg _)

end Gibbs.Transport
