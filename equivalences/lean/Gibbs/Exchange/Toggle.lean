import Gibbs.Exchange.Stage

/-! # Exchanging the whole interior toggles every seam pair -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {d R r s m n : ℕ} {Λ I Q T U W S A : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g b)
variable {L : Interaction d} {B C : Finset (Region d)} {X : Region d}
variable {D : Energy μ} {a : S ⊆ Λ}

def baseline (g b : Op (Bits Λ) →⋆ₐ[ℂ] Op μ) (L : Interaction d) :=
  g (total Λ L) + b (total Λ L)

lemma baseline_sum : baseline g b L = ∑ X ∈ supports Λ, coupled (g:=g) (b:=b) L X := by
  simp only [baseline,total,map_sum,coupled,sum_add_distrib]

lemma all_switched (W : Region d) :
    ∑ X ∈ seam Λ L W, delta v L W X =
      transform v W (baseline g b L) - baseline g b L := by
  rw [sum_subset seam_sub (fun _ hx e => inactive v hx e),baseline_sum,map_sum,
    ←sum_sub_distrib]
  rfl

lemma transform_base (h : Background v D L a) (m : W ⊆ S) :
    transform v W D.mat = D.mat + ∑ X ∈ seam Λ L W, delta v L W X := by
  obtain ⟨V,_,o,w⟩ := h
  change D.mat = baseline g b L + V at w
  rw [w,map_add,transform_off v a m o,all_switched]
  abel

lemma transform_stage (h : Background v D L a) (m : W ⊆ S) (t : HermitianOn Λ L)
    (k : B ⊆ seam Λ L W) :
    transform v W (stage v D t k).mat =
      (stage v D t (sdiff_subset : seam Λ L W\B ⊆ seam Λ L W)).mat := by
  have y : (∑ X ∈ B, transform v W (delta v L W X)) = -∑ X ∈ B, delta v L W X := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun _ l => delta_flip v L (mem_supports.mp (seam_sub (k l))).2 W
  rw [stage_mat,stage_mat,map_add,transform_base v h m,map_sum,y,
    ← sum_sdiff k,add_assoc,add_assoc,add_neg_cancel,add_zero]

end Gibbs.Exchange
