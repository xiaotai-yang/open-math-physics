import JointAreaLaws.Channel.Filter

/-! The spatial network computes the flag weights and the original complex evolution from the same local data. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process Data
variable {d n : ℕ} [NeZero d] {I J X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {p : Perm I} {B : I → Op (Z × Y)} {G : I → Energy (X × Y × Z)}
    {E : Finset I → Energy (I → X × Y × Z)} {P : I → Data d J X Y Z}
    {x η a w ε u : ℝ} {z : ℂ}

def score (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (j : J) (w : ℝ) (R : Finset (Finset I)) := estimate w (flagOp n p B P j) R

theorem log_score
    (h : Process.Circuit (buffer X (pairGates p B)) G E z (ticks n) x η)
    (ht : ticks n*z.re = 1/2) (hw : 0 < w) (ha : 0 ≤ a)
    (he : overhead (Fintype.card I) a (ticks n*η) w ≤ ε) (he' : ε ≤ 1/6)
    (hv : ∀ i,Realized n (P i) (G i) z a)
    (j : J) {R : Finset (Finset I)} (hR : Upward R) (hn : R.Nonempty) :
    0 < score n p B P j w R ∧ |log (score n p B P j w R)-log (total w E R)| ≤ 6*ε := by
  unfold Realized at hv
  choose F hF hf using hv
  have hh : flagOp n p B P j = branch (buffer X (pairGates p B)) F :=
    funext (flag_eq p B hF j)
  rw [score,hh]
  exact h.log_estimate ht hR hn hw ha he he' (fun _ _ i _ => hf i)

omit [NeZero d] [DecidableEq J] in
theorem chain_error
    (h : Process.Circuit (buffer X (pairGates p B)) G E z (ticks n) x η)
    (ht : ticks n*z.re ≤ 1/2) (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ a)
    (he : overhead (Fintype.card I) a (ticks n*η) w ≤ ε)
    (hu : total w E univ ≤ exp u * (E ∅).Z)
    (hv : ∀ i,Realized n (P i) (G i) z a) :
    sx (ticks n*z.re) (chainOp n p B P - heat (E ∅) (ticks n*z)) ≤
      ε * (exp (u*(ticks n*z.re))*Process.volume (E ∅) (ticks n*z.re)) := by
  unfold Realized at hv
  choose F hF hf using hv
  rw [Data.chain_eq p B hF]
  exact h.original ht hw hw' ha he hu hf

omit [NeZero d] [DecidableEq J] in
theorem normalized_error
    (h : Process.Circuit (buffer X (pairGates p B)) G E z (ticks n) x η)
    (ht : ticks n*z.re ≤ 1/2) (hw : 0 < w) (hw' : w ≤ 1) (ha : 0 ≤ a)
    (he : overhead (Fintype.card I) a (ticks n*η) w ≤ ε)
    (hu : total w E univ ≤ exp u * (E ∅).Z)
    (hv : ∀ i,Realized n (P i) (G i) z a) :
    sx (ticks n*z.re) (Complex.exp (-(log (E ∅).Z*(ticks n*z))) • chainOp n p B P -
      cp (E ∅).gibbs (ticks n*z)) ≤ ε * exp (u*(ticks n*z.re)) := by
  have hh := chain_error h ht hw hw' ha he hu hv
  rw [← mul_assoc] at hh
  have hr : ((ticks n:ℂ)*z).re = ticks n*z.re := by simp [Complex.mul_re]
  have hp : 0 ≤ ((ticks n:ℂ)*z).re := hr.symm ▸ mul_nonneg (Nat.cast_nonneg _) h.time.le
  have hl := normalize_error (M := chainOp n p B P) (D := E ∅)
    (ε := ε * exp (u*(ticks n*z.re))) hp (by rw [hr];exact hh)
  rwa [hr] at hl


end JointAreaLaws.Channel
