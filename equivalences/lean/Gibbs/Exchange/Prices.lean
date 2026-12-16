import Gibbs.Exchange.Reverse

/-! # Uniform local costs for all partial exchanges -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
  {H : Sample d} {F : Family d}
variable {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b)
  {D : Energy μ} {a : S ⊆ H.sites} {L : Interaction d} {B C : Finset (Region d)}
variable {G : Region d} {j : T ⊆ H.sites} {Y : Op (Twin T)}

def value (D : Energy μ) (t : HermitianOn H.sites L) (W : Region d)
    (j : T ⊆ H.sites) (Y : Op (Twin T)) (B : Finset (Region d)) : ℂ :=
  if h : B ⊆ seam H.sites L W then (stage v D t h).gibbs.mean (see v j Y) else 0

lemma value_eq (t : HermitianOn H.sites L) (j : T ⊆ H.sites)
    (k : B ⊆ seam H.sites L W) :
    value v D t W j Y B = (stage v D t k).gibbs.mean (see v j Y) := dif_pos k

lemma starting (t : HermitianOn H.sites L) (j : T ⊆ H.sites) :
    value v D t W j Y ∅ = D.gibbs.mean (see v j Y) := by
  rw [value_eq v t j (empty_subset _)]
  exact D.mean_eq_of_mat_eq (by rw [stage_mat,sum_empty,add_zero]) _

lemma prices (k : Rate H R K c) (z : 0 < K) (p : CompactChange.Register g)
    (q : CompactChange.Register b) (h : Background v D L a) (t : HermitianOn H.sites L)
    (i : G ⊆ S) (u : Disjoint T G) (r : Identical H.sites G L H.D) (d₀ : W ⊆ S)
    (j : T ⊆ H.sites) (y : Y.IsHermitian) (n : ‖Y‖ ≤ 1) :
    Prices H.sites G (seam H.sites L W) R K c (value v D t W j Y) := by
  intro B C m f s l e
  rw [value_eq v t j (m.trans f),value_eq v t j f]
  rcases e with e|e
  · exact first v k z p q h t i u r l _ _ m e j y n
  exact second v k z p q h t i u r l d₀ _ _ m e j y n

end Gibbs.Exchange
