import Gibbs.Open3.Quantum
import Mathlib.Tactic.NoncommRing

/-!
# Strict propagation bound for a commuting presentation

We allow arbitrary operator summands on the ambient algebra, including
scalars and terms whose assigned support overestimates the true support.
No bound on the number, norm or adjoints of the terms is needed.
-/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}

def CommutingPresentation (H : Op (Bits Λ)) (R : ℕ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (P : ι → Region d) (f : ι → Op (Bits Λ)),
    H = ∑ i ∈ I, f i ∧
    (∀ i ∈ I, Small (P i) R ∧ Supported (P i) (f i)) ∧
    (∀ i ∈ I, ∀ j ∈ I, Commute (f i) (f j))

def UniformCommuting (F : Family d) : Prop :=
  ∃ R, ∀ S ∈ F, CommutingPresentation S.energy.mat R

def bracket (A B : Op (Bits Λ)) := A*B - B*A

def nested (H A : Op (Bits Λ)) : ℕ → Op (Bits Λ)
  | 0 => A
  | n+1 => bracket H (nested H A n)

lemma bracket_zero : bracket A B = 0 ↔ Commute A B := sub_eq_zero

lemma jacobi (H : Op (Bits Λ)) (e : Commute A B) :
    Commute (bracket H A) B ↔ Commute A (bracket H B) := by
  have h : bracket (bracket H A) B + bracket A (bracket H B) = bracket H (bracket A B) := by
    unfold bracket
    noncomm_ring
  rw [bracket_zero.mpr e,bracket_zero.mpr (Commute.zero_right H)] at h
  rw [← bracket_zero,← bracket_zero (A := A),eq_neg_of_add_eq_zero_left h,neg_eq_zero]

lemma stable (n : ℕ) (u : Commute H B) (k : Commute A B) : Commute (nested H A n) B := by
  induction n with
  | zero => exact k
  | succ n ih =>
    rw [nested,jacobi _ ih,bracket_zero.mpr u]
    exact Commute.zero_right _

lemma bracket_sum {ι : Type} (I : Finset ι) (f : ι → Op (Bits Λ)) (A : Op (Bits Λ)) :
    bracket (∑ i ∈ I, f i) A = ∑ i ∈ I, bracket (f i) A := by
  simp only [bracket,sum_mul,mul_sum,sum_sub_distrib]

lemma CommutingPresentation.confined (p : CommutingPresentation H R)
    (e : ¬ Near R x.val y.val) (n : ℕ) :
    Commute (nested H (onsite Λ (x,0)) n) (onsite Λ (y,0)) := by
  obtain ⟨ι,I,P,f,rfl,loc,pair⟩ := p
  have j : x.val ≠ y.val := fun i => e (by rw [i];exact near_self _ _)
  induction n with
  | zero => exact onsite_commute j 0 0
  | succ n ih =>
    rw [nested,jacobi _ ih,bracket_sum]
    refine Commute.sum_right _ _ _ fun i k => ?_
    by_cases l : y.val ∈ P i
    · have a : x.val ∉ P i := fun t => e ((loc i k).1 _ t _ l)
      have m := stable n (Commute.sum_left I f (f i) (fun _ h => pair _ h _ k))
        (((loc i k).2.off x a).1.symm)
      exact (m.mul_right ih).sub_right (ih.mul_right m)
    rw [bracket_zero.mpr ((loc i k).2.off y l).1]
    exact Commute.zero_right _

lemma table_presentation {D : Interaction d} (u : RangeOn Λ D R)
    (h : ∀ X ∈ supports Λ, ∀ Y ∈ supports Λ, Commute (term Λ D X) (term Λ D Y)) :
    CommutingPresentation (total Λ D) R := by
  refine ⟨Region d,supports Λ,fun X => if D X = 0 then ∅ else X,term Λ D,rfl,?_,h⟩
  intro X i
  have j := (mem_supports.mp i).2
  rw [term_eq j]
  dsimp only
  split
  next e =>
    rw [e,map_zero]
    exact ⟨fun _ k => (notMem_empty _ k).elim,
      fun _ _ => ⟨Commute.zero_left _,Commute.zero_left _⟩⟩
  next e => exact ⟨u _ i e,Supported.of_local j _⟩

end Gibbs.Open3
