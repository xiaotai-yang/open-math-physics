import Gibbs.Exchange.Transform

/-! # A paired term vanishes from the difference away from the cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g b)

def tandem (X : Op ι) := leftOp ι ι X + rightOp ι ι X

lemma tandem_herm {X : Op ι} (h : X.IsHermitian) : (tandem X).IsHermitian :=
  (embed_hermitian _ h).add (embed_hermitian _ h)

lemma forward (a : I ⊆ W) (X : Op (Bits I)) :
    Patch.flip I W (leftOp _ _ X) = rightOp _ _ X := by
  rw [Patch.exchange_on a]
  rfl

lemma backward (a : I ⊆ W) (X : Op (Bits I)) :
    Patch.flip I W (rightOp _ _ X) = leftOp _ _ X := by
  rw [← forward a,Patch.twice]

lemma unchanged (a : I ⊆ W) (X : Op (Bits I)) :
    Patch.flip I W (tandem X) = tandem X := by
  rw [tandem,map_add,forward a,backward a,add_comm]

def coupled (L : Interaction d) (X : Region d) := g (term Λ L X) + b (term Λ L X)

lemma coupled_eq (L : Interaction d) (i : I ⊆ Λ) :
    coupled (g:=g) (b:=b) L I = see v i (tandem (L I)) := by
  rw [coupled,term_eq i,tandem,map_add,see_left,see_right]

def delta (L : Interaction d) (W X : Region d) :=
  transform v W (coupled (g:=g) (b:=b) L X) - coupled (g:=g) (b:=b) L X

lemma delta_eq (L : Interaction d) (i : I ⊆ Λ) (W : Region d) :
    delta v L W I = see v i (Patch.flip I W (tandem (L I)) - tandem (L I)) := by
  rw [delta,coupled_eq v L i,transform_local,map_sub]

lemma delta_flip (L : Interaction d) (i : I ⊆ Λ) (W : Region d) :
    transform v W (delta v L W I) = -delta v L W I := by
  rw [delta_eq v L i,transform_local,map_sub,Patch.twice,←map_neg,neg_sub]

end Gibbs.Exchange
