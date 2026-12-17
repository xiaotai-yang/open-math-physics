import Magnets.Release.Average

/-!
# Adaptive removal of the intervening sites

Choose the next basis perpendicular to the two real correlations with
G. This keeps its conditional mean fixed, so each covariance is the
average of those of the children. The cost has the same averaging law.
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

theorem Tests.adaptive (k : Tests s Λ S T c d) (u : 0 ≤ c) (v : 0 ≤ d)
    (l : S ⊆ Λ) (q : Disjoint S T)
    (a : Supported S A) (g : Supported T G) (e : G.IsHermitian)
    (h : ‖A‖ ≤ 1) (m : ‖G‖ ≤ 1) (w : 0 < t)
    (i : U ⊆ Λ \ (S ∪ T)) (b : Branch s ρ)
    (f : Frozen ρ ((Λ \ (S ∪ T)) \ U)) :
    ‖covariance ρ A G‖ ≤ 4*(t+cost s ρ S T c d/t) := by
  induction U using Finset.induction_on generalizing ρ with
  | empty =>
    rw [sdiff_empty] at f
    exact (recover_region k u v l q b f).cov a g q h m w
  | @insert x U z ih =>
    have y := mem_sdiff.mp (i (mem_insert_self x U))
    let j : Λ := ⟨x,y.1⟩
    have r : j.val ∉ S := fun r => y.2 (mem_union_left _ r)
    have p : j.val ∉ T := fun r => y.2 (mem_union_right _ r)
    have d' : U ⊆ Λ \ (S ∪ T) := (subset_insert _ _).trans i
    have a' : (Λ \ (S ∪ T)) \ U ⊆ Insert.insert j.val ((Λ \ (S ∪ T)) \ Insert.insert x U) := by
      intro o t
      by_cases c : o = x
      · exact mem_insert.mpr (Or.inl c)
      exact mem_insert.mpr (Or.inr (by simpa [c] using t))
    obtain ⟨o,y⟩ := preserve ρ g e p
    obtain ⟨σ,τ,j'⟩ := b.split o j
    exact j'.inherit a g r p y
      (fun t => ih d' j'.yes.branch (j'.yes.freeze t f a'))
      (fun t => ih d' j'.no.branch (j'.no.freeze t f a'))

theorem Tests.cov (k : Tests s Λ S T c d) (u : 0 ≤ c) (v : 0 ≤ d)
    (l : S ⊆ Λ) (q : Disjoint S T)
    (a : Supported S A) (g : Supported T G) (e : G.IsHermitian)
    (h : ‖A‖ ≤ 1) (m : ‖G‖ ≤ 1) (w : 0 < t) (b : Branch s ρ) :
    ‖covariance ρ A G‖ ≤ 4*(t+cost s ρ S T c d/t) :=
  k.adaptive u v l q a g e h m w (Subset.refl _) b (fun _ f =>
    ((mem_sdiff.mp f).2 (mem_sdiff.mp f).1).elim)

end Magnets.Lee
