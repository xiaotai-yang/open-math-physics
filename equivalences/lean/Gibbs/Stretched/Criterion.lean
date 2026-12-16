import Gibbs.Stretched.Envelope

/-! # One radius implies stretched-exponential insensitivity for every test region -/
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
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

def Estimate (F : Family d) (C c : ℝ) : Prop :=
  ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites), I.Nonempty → ∀ r : ℕ,
    InsensitiveAt H I i r (sqrt I.card * (C * exp (-c * (r:ℝ)^power d)))

lemma from_sequence {K : ℝ} (d R : ℕ) (p : 0 ≤ J) (x : 0 < s) (y : R ≤ s)
    (u : 0 < K) (v : K ≤ 1) :
    ∃ D a : ℝ, 0 < D ∧ 0 < a ∧ ∀ F : Family d, Bounds F R J →
      SequenceAt F s K → Estimate F D a := by
  obtain ⟨C,c,h,q,t⟩ := improve_broad (bounded d R p)
  obtain ⟨D,a,l,g,w⟩ := uniform_envelope d x u v h q
  refine ⟨D,a,l,g,?_⟩
  intro F b seq H o I i j r
  rcases w r with k | ⟨n,m,f⟩
  · have e : 1 ≤ sqrt (I.card:ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr j.card_pos)
    exact (insensitive_two H I i r).relax le_rfl
      (k.trans (le_mul_of_one_le_left (by positivity) e))
  · have z := lower d n s
    have z' := t F (contains b) _ (x.trans_le z) (y.trans z) _ (rate_pos u n).le
      (rate_le u v n) (seq n)
    exact z'.relax m f H o I i

/-- Uniform threshold first, uniform decay constants after the common
witness radius, and only then the sample family. -/
theorem criterion (d R : ℕ) (p : 0 ≤ J) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ R ≤ N ∧ 0 < ε ∧ ∀ s ≥ N,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ F : Family d, Bounds F R J →
        BoundaryAt F (need d) s ε → Estimate F C c := by
  obtain ⟨K,N,u,v,x,y,w⟩ := sequence d R p
  refine ⟨N,rate K 0,x,y,rate_pos u 0,fun s j => ?_⟩
  obtain ⟨C,c,l,g,r⟩ := from_sequence d R p (x.trans_le j) (y.trans j) u v
  exact ⟨C,c,l,g,fun F b z => r F b (w s j F b z)⟩

end Iteration

variable {d : ℕ} {F : Family d}

def Stretched (F : Family d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Iteration.Estimate F C c

theorem Qualitative.stretched (q : Qualitative F) (h : Regular F) : Stretched F := by
  obtain ⟨R,J,b⟩ := h
  obtain ⟨N,ε,_,_,e,k⟩ := Iteration.criterion d R b.nonneg
  obtain ⟨s,j,z⟩ := q.witness (need d) N e
  obtain ⟨C,c,p,u,w⟩ := k s j
  exact ⟨C,c,p,u,w F b z⟩

end Gibbs
