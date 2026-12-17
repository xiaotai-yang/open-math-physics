import Magnets.Signal.Sign
import Gibbs.Propagation.Input

/-! # Prescribing marginals on disjoint sets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ X Y : Region d}

def splice (i : X ⊆ Λ) (ρ σ : State (Bits Λ)) :=
  ((reduce i ρ).prod (reduce (sdiff_subset : Λ \ X ⊆ Λ) σ)).relabel (split i)

lemma splice_on (i : X ⊆ Λ) (ρ σ : State (Bits Λ)) (A : Op (Bits X)) :
    (splice i ρ σ).mean (localOp i A) = ρ.mean (localOp i A) := by
  rw [splice, localOp, onFactor_apply, State.relabel_mean, State.prod_mean,
    State.mean_one, mul_one,reduce_mean]
  rfl

lemma splice_off (i : X ⊆ Λ) (ρ σ : State (Bits Λ))
    (j : Y ⊆ Λ) (p : Disjoint Y X) (A : Op (Bits Y)) :
    (splice i ρ σ).mean (localOp j A) = σ.mean (localOp j A) := by
  let k : Y ⊆ Λ \ X := subset_sdiff.mpr ⟨j,p⟩
  rw [← localOp_trans k (sdiff_subset : Λ \ X ⊆ Λ),splice,localOp_complement i,
    State.relabel_mean,State.prod_mean,State.mean_one,one_mul,reduce_mean,
    localOp_complement i]

lemma prepare {α : Type*} (X : α → Region d) (i : ∀ x, X x ⊆ Λ)
    (ρ : α → State (Bits Λ)) (D : Finset α)
    (p : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (X x) (X y)) :
    ∃ σ : State (Bits Λ), ∀ x ∈ D, ∀ A,
      σ.mean (localOp (i x) A) = (ρ x).mean (localOp (i x) A) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨(Sample.blank Λ).gibbs,by simp⟩
  | @insert y D hy ih =>
    obtain ⟨σ,hσ⟩ := ih (fun x hx z hz => p x (mem_insert_of_mem hx) z (mem_insert_of_mem hz))
    refine ⟨splice (i y) (ρ y) σ,fun x hx A => ?_⟩
    rcases mem_insert.mp hx with rfl|h
    · exact splice_on _ _ _ _
    · rw [splice_off _ _ _ _ (p x hx y (mem_insert_self _ _) (by rintro rfl; contradiction)),
        hσ x h]

def Separated {Λ : Region d} (r : ℕ) (D : Finset Λ) :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬Near (r+r) x.val y.val

lemma Separated.patches {r : ℕ} {D : Finset Λ} (p : Separated r D)
    (x : Λ) (hx : x ∈ D) (y : Λ) (hy : y ∈ D) (h : x ≠ y) :
    Disjoint (hood Λ {x.val} r) (hood Λ {y.val} r) := by
  apply disjoint_left.mpr
  intro z i j
  exact p x hx y hy h ((mem_ball.mp (hood_ball Λ x.val r i)).trans
    (mem_ball.mp (hood_ball Λ y.val r j)).symm)

end Magnets
