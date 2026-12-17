import Magnets.Release.Transfer

/-!
# Measuring a region and producing a scalar compression on its complement

At each step one of the two children has a favorable combination of
remaining cost and probability. All sites outside the two regions may
have been frozen in arbitrary real directions.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

theorem recover_region (k : Tests s Λ S T c d) (a : 0 ≤ c) (b : 0 ≤ d)
    (l : S ⊆ Λ) (h : Disjoint S T) (r : Branch s ρ)
    (f : Frozen ρ (Λ \ (S ∪ T))) : Success ρ T (cost s ρ S T c d) := by
  induction S using Finset.induction_on generalizing ρ with
  | empty =>
    rw [empty_union] at f
    simpa [cost,indices] using r.success f
  | @insert x S e ih =>
    let i : Λ := ⟨x,l (mem_insert_self _ _)⟩
    have m : i.val ∈ Insert.insert x S := mem_insert_self _ _
    have n : i.val ∉ T := disjoint_left.mp h m
    have v : S ⊆ Insert.insert x S := subset_insert _ _
    have u : Λ \ (S ∪ T) ⊆ Insert.insert i.val (Λ \ (Insert.insert x S ∪ T)) := by
      intro y j
      by_cases w : y = x
      · exact mem_insert.mpr (Or.inl w)
      exact mem_insert.mpr (Or.inr (by simpa [w] using j))
    obtain ⟨σ,τ,g⟩ := r.split Compass.vertical i
    have y : prob ρ (Compass.vertical.test i) * cost s σ S T c d +
        prob ρ (Compass.vertical.flip.test i) * cost s τ S T c d + fee s ρ i T c d =
        cost s ρ (Insert.insert x S) T c d := by
      rw [g.cost (S:=S) e n]
      exact (cost_add i (S:=S) e s ρ T c d).symm
    rcases split_pick (prob_pos ρ (Compass.vertical.proj i))
      (prob_pos ρ (Compass.vertical.flip.proj i)) (Compass.vertical.prob_sum i ρ)
      (r.fee_pos i T a b) y with ⟨p,w⟩|⟨p,w⟩
    · exact g.yes.transfer (Or.inl rfl) r k m n p w
        (ih (k.restrict v) (v.trans l) (h.mono_left v) g.yes.branch (g.yes.freeze p f u))
    exact g.no.transfer (Or.inr rfl) r k m n p w
      (ih (k.restrict v) (v.trans l) (h.mono_left v) g.no.branch (g.no.freeze p f u))

end Magnets.Lee
