import Gibbs.Rotation.Vacuum

/-! # Restriction, inclusion and probabilities of events -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma wt_under {μ : Type} [Fintype μ] [DecidableEq μ] (ρ : State μ)
    {A B : Op μ} (p : Projection A) (q : Projection B) (s : A * B = A) :
    wt ρ A ≤ wt ρ B := by
  have z := congrArg conjTranspose s
  rw [conjTranspose_mul,p.herm.eq,q.herm.eq] at z
  apply monotone
  have k := posSemidef_conjTranspose_mul_self (B-A)
  rwa [conjTranspose_sub,q.herm.eq,p.herm.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    s,z,p.sq,q.sq,sub_self,sub_zero] at k

lemma pass_local (v : Vacuum D) (i : I ⊆ Λ) : Local D i (pass v Λ I) := by
  rw [pass_at v i]
  exact Local.at _ _ _

lemma miss_local (v : Vacuum D) (i : I ⊆ Λ) : Local D i (miss v Λ I) := by
  rw [miss_at v i];exact fail_local _ _

lemma pass_hit (v : Vacuum D) (Λ I : Region d) :
    (v.state Λ).mean (pass v Λ I) = 1 := by
  have h := same_tests (v.read (inter_subset_left : Λ ∩ I ⊆ Λ)) (v.state (Λ ∩ I)).mat
  rw [State.onAlgebra_mean,hit (v.pure _)] at h
  exact h

lemma pass_miss (v : Vacuum D) (Λ : Region d) (t : I ⊆ T) :
    miss v Λ I * pass v Λ T = 0 := by
  rw [miss,Matrix.sub_mul,one_mul,absorbed v Λ t,sub_self]

lemma miss_mul (v : Vacuum D) (Λ : Region d) (t : I ⊆ T) :
    miss v Λ I * miss v Λ T = miss v Λ I := by
  unfold miss
  rw [Matrix.mul_sub,mul_one,show (1-pass v Λ I)*pass v Λ T = 0 from pass_miss v Λ t,sub_zero]

lemma wt_mono (v : Vacuum D) (ρ : State (D.V Λ)) (t : I ⊆ T) :
    wt ρ (miss v Λ I) ≤ wt ρ (miss v Λ T) :=
  wt_under ρ (miss_proj v Λ I) (miss_proj v Λ T) (miss_mul v Λ t)

lemma wt_loss (v : Vacuum D) (ρ : State (D.V Λ)) (i : I ⊆ Λ) :
    wt ρ (miss v Λ I) = v.loss ρ i := by rw [miss_at v i];rfl

lemma pass_embed (v : Vacuum D) (i : I ⊆ Λ) {X : Region d} (e : X ⊆ I) :
    D.incl i (pass v I X) = pass v Λ X := by
  rw [pass_at v e,pass_at v (e.trans i),successOn,successOn,D.nest]

lemma miss_embed (v : Vacuum D) (i : I ⊆ Λ) {X : Region d} (e : X ⊆ I) :
    D.incl i (miss v I X) = miss v Λ X := by
  rw [miss,miss,map_sub,map_one,pass_embed v i e]

end Rotation
end Gibbs
