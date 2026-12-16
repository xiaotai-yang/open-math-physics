import Gibbs.CommonFlow.Pull

/-! # The common motion contributes nonpositively to both derivatives -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

theorem metric (l : Good L) (p : D.PosDef) (q : S.PosDef) (A : Op μ) :
    diff D S A (dual L D) (dual L S) (dual L A) ≤ 0 := by
  have i : (motion L D 0).PosDef := by rw [TraceDual.starts];exact p
  have j : (motion L S 0).PosDef := by rw [TraceDual.starts];exact q
  have d := KernelFlow.metric (starts L D) (starts L S) (starts L A) i j
  simp only [TraceDual.starts] at d
  apply sign d
  filter_upwards [self_mem_nhdsWithin,remains l p,remains l q] with t r v w
  rw [TraceDual.starts,TraceDual.starts,TraceDual.starts]
  have h := l.schwarz (show (0:ℝ) < t from r).le
  exact Trial.contracts h p q v w (pull h D) (pull h S) (pull h A)

theorem entropy (l : Good L) (p : D.PosDef) (q : S.PosDef) :
    change D S (dual L D) (dual L S) ≤ 0 := by
  have i : (motion L D 0).PosDef := by rw [TraceDual.starts];exact p
  have j : (motion L S 0).PosDef := by rw [TraceDual.starts];exact q
  have d := KernelFlow.divergence (starts L D) (starts L S) i j
  simp only [TraceDual.starts] at d
  apply sign d
  filter_upwards [self_mem_nhdsWithin,remains l p,remains l q] with t r v w
  rw [TraceDual.starts,TraceDual.starts]
  have h := l.schwarz (show (0:ℝ) < t from r).le
  exact Trial.processes h p q v w (pull h D) (pull h S)

end Gibbs.CommonFlow
