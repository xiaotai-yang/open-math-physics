import Gibbs.Transport.Edge

/-! # An incident norm charge on exceptional sites -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
def change (ρ σ : State (Bits Λ)) (A : Op (Bits Λ)) :=
  (σ.mean A).re - (ρ.mean A).re

lemma crude (ρ σ : State (Bits Λ)) (D : Interaction d) (X : Region d) :
    change ρ σ (term Λ D X) ≤ 2 * ‖D X‖ := by
  have b (τ : State (Bits Λ)) := (Complex.abs_re_le_norm _).trans
    ((τ.mean_bound _).trans (term_bound Λ D X))
  unfold change
  linarith only [(abs_le.mp (b ρ)).1,(abs_le.mp (b σ)).2]

lemma Moves.charge (p : Moves (H := H) j T ρ σ) (a : ρ.Faithful) (z : 0 ≤ δ)
    (q : Safe (H := H) j ρ T R Z δ) (r : RangeOn H.sites H.D R)
    (h : X ∈ crossing H.sites I) :
    change ρ σ (Gibbs.term H.sites H.D X) ≤
      piecesPerTerm d R * δ * ‖H.D X‖ + 2 * (if ¬Disjoint X Z then ‖H.D X‖ else 0) := by
  by_cases o : ¬Disjoint X Z
  · rw [if_pos o]
    exact (crude _ _ _ _).trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (pieces_pos d R).le z) (norm_nonneg _)))
  rw [if_neg o,mul_zero,add_zero]
  by_cases t : H.D X = 0
  · have g := crude ρ σ H.D X
    rw [t,norm_zero,mul_zero]
    rwa [t,norm_zero,mul_zero] at g
  have k := (mem_sdiff.mp h).1
  obtain ⟨x,u,m,y,w,n⟩ := endpoints h
  have b := r X k t
  obtain ⟨U,l,f⟩ := q x m y ((mem_supports.mp k).2 w) n (b x u y w)
    (fun hz => o (not_disjoint_iff.mpr ⟨x,u,hz⟩))
  refine p.term a z f k b (Subset.trans ?_ l)
  intro i r
  obtain ⟨r,s⟩ := mem_inter.mp r
  exact mem_hood.mpr ⟨s,x,mem_singleton_self _,b x u i r⟩

end Gibbs.Transport
