import Gibbs.Marginals.Swap

/-! # Applying an interior channel without touching its commutant -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {α β : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {T S : Generator ι} {L : Generator μ} {e : μ ≃ ι × κ}
  {a b c t δ ε : ℝ}
structure Lift (f : Op ι →⋆ₐ[ℂ] Op μ) (T : Generator ι) (L : Generator μ) : Prop where
  ucp : UCP L
  test : ∀ X Y, (∀ Z, Commute Y (f Z)) → L (f X * Y) = f (T X) * Y

lemma lift (f : Op ι →⋆ₐ[ℂ] Op μ) (p : UCP T) : ∃ L, Lift f T L := by
  obtain ⟨⟨V,v⟩,u⟩ := p
  let L := ∑ i, sandwich (f (V i))
  have h (X : Op ι) (Y : Op μ) (c : ∀ Z, Commute Y (f Z)) :
      L (f X * Y) = f (T X) * Y := by
    rw [v,Kraus.apply,map_sum,Finset.sum_mul]
    unfold L
    rw [ContinuousLinearMap.sum_apply]
    exact sum_congr rfl fun i _ => by
      simp only [sandwich_apply,map_mul,embed_star,Matrix.mul_assoc,(c (V i)).eq]
  refine ⟨L,⟨⟨.mk (fun i => f (V i)) ?_,?_⟩,h⟩⟩
  · intro A
    simp only [L,ContinuousLinearMap.sum_apply,sandwich_apply,Kraus.apply]
  · simpa only [u,map_one,mul_one] using h 1 1 fun _ => Commute.one_left _

lemma Lift.interior (p : Lift f T L) (X : Op ι) : L (f X) = f (T X) := by
  simpa using p.test X 1 fun _ => Commute.one_left _

lemma Lift.exterior (p : Lift f T L) (u : UCP T)
    {Y : Op μ} (c : ∀ Z, Commute Y (f Z)) : L Y = Y := by
  simpa [u.one] using p.test 1 Y c

end Gibbs.Transport
