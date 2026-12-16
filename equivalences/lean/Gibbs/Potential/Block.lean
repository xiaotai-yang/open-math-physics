import Gibbs.Transport.Information

/-! # Information across an arbitrary block inside the current region -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
def block (ρ : State (Bits Λ)) (B W : Region d) :=
  H ρ (W ∩ B) + H ρ (W \ B) - H ρ W

lemma block_full (ρ : State (Bits Λ)) (b : B ⊆ Λ) :
    block ρ B Λ = info ρ B := by
  rw [block,inter_eq_right.mpr b,full,info]

lemma empty (ρ : State (Bits Λ)) (B : Region d) : 0 ≤ block ρ B ∅ := by
  have e (σ : State (Bits (∅ : Region d))) : 0 ≤ σ.vonNeumann := by
    rw [State.vonNeumann,State.negEntropy,neg_nonneg]
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (σ.pos _) ?_
    apply log_nonpos (σ.pos i)
    exact (single_le_sum (f := σ.p) (fun j _ => σ.pos _) (mem_univ i)).trans_eq σ.sum
  simpa [block,entropy ρ (empty_subset Λ)] using e (sub ρ (empty_subset Λ))

lemma inside (ρ : State (Bits Λ)) (u : X ⊆ B) (W : Region d) :
    block ρ B W - block ρ B (W \ X) = missed ρ X (W ∩ B) W := by
  have h : (W \ X) ∩ B = (W ∩ B) \ X := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  have k : (W \ X) \ B = W \ B := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,fun p => t.2 (u p)⟩,t.2⟩⟩
  rw [block,block,h,k,missed]
  ring

end Gibbs.Potential
