import Gibbs.DecaySpace.Seed

/-! # The full lifted generator preserves arbitrary spatial moments -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

open CompactChange

def demand (d p : ℕ) := need p (step d)

theorem uniform (h : Regular F) (p : ℕ) (k : 0 < b) :
    ∃ C > 0, ∀ {H : Sample d}, H ∈ F → ∀ {x : Site d} {M : Op (Block H)},
      Tiny (Layout.data d) x (demand d p) b M →
      Tiny (Layout.data d) x p C (Synthesis.sampler H M) := by
  obtain ⟨r,a,e⟩ := Reach.uniform h (demand d p)
  let L := bound p (step d) r a b
  have v : 0 < L := bound_pos e.coef k _ _ _
  have t := budget_pos d
  refine ⟨3*L*Weight.budget d,by positivity,?_⟩
  intro H i x M m
  have z (y : H.sites) : Tiny (Layout.data d) x p (3*L*Weight.w (step d) x y.val)
      (∑ j, Synthesis.lifted H.energy (onsite H.sites (y,j)) M) := by
    have l := Moment.const_sum (X:=univ)
      (fun j _ => seed (p:=p) (q:=step d) e k i m y j)
    simpa only [card_univ,Axis,Fintype.card_fin,Nat.cast_ofNat,←mul_assoc,L] using l
  rw [Synthesis.sampler,ContinuousLinearMap.sum_apply,Fintype.sum_prod_type]
  refine Moment.mono (Moment.sum (X:=univ) fun y _ => z y) ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Weight.row _ _) (by positivity)


end Gibbs.DecaySpace
