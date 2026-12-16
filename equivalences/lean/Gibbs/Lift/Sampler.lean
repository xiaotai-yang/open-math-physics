import Gibbs.Lift.Doubled

/-! # Summing the seeds gives the exact sampler with arbitrary idle memory -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

variable [Nonempty μ] {P₀ : ι → Op μ}

theorem Doubled.sum {L : ι → Generator μ} {T : ι → Generator (μ × μ)}
    (k : ∀ i, Doubled D (L i) (T i)) :
    Doubled D (∑ i, L i) (∑ i, T i) where
  unit := by rw [ContinuousLinearMap.sum_apply]; exact sum_eq_zero (fun i _ => (k i).unit)
  fixes := by
    intro A
    rw [ContinuousLinearMap.sum_apply,←State.meanMap_apply,map_sum]
    exact sum_eq_zero (fun i _ => (k i).fixes A)
  physical := by
    intro X
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
    change _ = leftOp μ μ _
    rw [map_sum]
    exact sum_congr rfl fun i _ => (k i).physical X
  loss := by
    intro κ _ _
    choose B u using fun i => (k i).loss κ
    rw [amplify_sum]
    exact ⟨_,HasLoss.sum u⟩

theorem seed (D : Energy μ) (p : P.IsHermitian) :
    ∃ G V, Jumps (CKG.single D P) G (V : μ × μ → Op μ) ∧
      Doubled D (CKG.single D P) (evolution D (parent D G V) V) := by
  obtain ⟨G,V,b⟩ := CKG.single_kraus D P
  exact ⟨G,V,b,builds (represents D b) b (CKG.single_unital _ _) (CKG.single_stationary D p)⟩

theorem sampler (D : Energy μ) (p : ∀ i, (P₀ i).IsHermitian) :
    ∃ T, Doubled D (CKG.generator D P₀) T := by
  choose G V _ u using fun i => seed D (p i)
  exact ⟨_,Doubled.sum u⟩

end Gibbs.Lift
