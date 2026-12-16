import Gibbs.Exchange.Prices
import Gibbs.Planar.Overlap

/-! # The unexchanged pairs are paid for by their incident strength -/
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

def Affordable (Λ G : Region d) (E : Finset (Region d)) (R : ℕ) (K c M : ℝ) :=
  ∃ B ⊆ E, (∀ f, Prices Λ G E R K c f → ‖f B - f ∅‖ ≤ 1/4) ∧
    ∃ I : Region d, I ⊆ Λ ∧ (I.card:ℝ) ≤ M ∧ ∀ X ∈ E\B, ¬Disjoint X I

omit [Nonempty μ] in
lemma stage_empty (t : HermitianOn H.sites L) (W : Region d) :
    (stage v D t (empty_subset (seam H.sites L W))).mat = D.mat := by
  rw [stage_mat,sum_empty,add_zero]

lemma final (h : Background v D L a) (d₀ : W ⊆ S) (j : T ⊆ H.sites) (l : T ⊆ W)
    (t : HermitianOn H.sites L) (X : Op (Bits T)) :
    (stage v D t (Subset.refl (seam H.sites L W))).gibbs.mean
      (see v j (leftOp _ _ X)) = D.gibbs.mean (b (localOp j X)) := by
  have e : transform v W D.mat = (stage v D t (Subset.refl (seam H.sites L W))).mat := by
    rw [stage_mat,transform_base v h d₀]
  have r := preserves (D:=D) (switch_unit v W) e.symm (see v j (rightOp _ _ X))
  change (stage v D t _).gibbs.mean (transform v W _) = _ at r
  rwa [transform_local,backward l,see_right] at r

lemma payment {M : ℝ} (h : Background v D L a) (d₀ : W ⊆ S) (j : T ⊆ H.sites) (l : T ⊆ W)
    (t : HermitianOn H.sites L) (ib : Incident H.sites L J) (pos : 0 ≤ J)
    (X : Op (Bits T)) (n : ‖X‖ ≤ 1)
    (p : Prices H.sites G (seam H.sites L W) R K c (value v D t W j (leftOp _ _ X)))
    (f : Affordable H.sites G (seam H.sites L W) R K c M) :
    ‖(D.gibbs.mean (g (localOp j X)) - D.gibbs.mean (b (localOp j X)))/2‖ ≤
      1 - Planar.reserve (4*(J*M)) := by
  obtain ⟨B,u,w,I,i,m,y⟩ := f
  have r := w _ p
  rw [value_eq v t j u,starting] at r
  rw [←final v h d₀ j l t,←see_left v]
  have z := (embed_norm (see v j) _).trans ((embed_norm (leftOp _ _) X).trans n)
  apply Planar.last_change (stage v D t u) _ _ z ((D.gibbs.mean_bound _).trans z) r
  rw [stage_add v D t u (Subset.refl _) u,add_sub_cancel_left]
  exact (residual_cost v ib i sdiff_subset y).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m pos) (by norm_num))

end Gibbs.Exchange
