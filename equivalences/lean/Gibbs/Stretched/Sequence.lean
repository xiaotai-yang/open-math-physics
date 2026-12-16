import Gibbs.Stretched.Recurrence

/-! # One good radius gives a uniform sequence of improving tests -/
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

def models (d R : ℕ) (J : ℝ) : Family d :=
  {H | RangeOn H.sites H.D R ∧ Incident H.sites H.D J}

lemma bounded (d R : ℕ) (p : 0 ≤ J) : Bounds (models d R J) R J :=
  ⟨p,fun _ b => b.1,fun _ b => b.2⟩

lemma contains (b : Bounds F R J) : F ⊆ models d R J :=
  fun {H} v => ⟨b.range H v,b.incident H v⟩

def SequenceAt (F : Family d) (s : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, BoundaryAt F (need d) (zoom d^n*s) (rate K n)

lemma lower (d n s : ℕ) : s ≤ zoom d^n*s := by
  have h : 0 < zoom d := lt_of_lt_of_le (by norm_num) (zoom_two d)
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem sequence (d R : ℕ) (p : 0 ≤ J) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ K ≤ 1 ∧ 0 < N ∧ R ≤ N ∧
      ∀ s ≥ N, ∀ F : Family d, Bounds F R J →
        BoundaryAt F (need d) s (rate K 0) → SequenceAt F s K := by
  obtain ⟨C,c,h,q,t⟩ := (bounded d R p).improve_uniform (need d)
  obtain ⟨K,N,u,v,g⟩ := scalar h q (zoom_two d)
  refine ⟨K,N+R+1,u,v,by omega,by omega,?_⟩
  intro s j F b a n
  induction n with
  | zero => simpa using a
  | succ n ih =>
    have y := lower d n s
    rw [pow_succ', mul_assoc]
    exact (t F (contains b) _ (by omega) (by omega) _ (rate_pos u n).le
      (rate_le u v n) ih).relax (g s (by omega) n)

end Iteration
end Gibbs
