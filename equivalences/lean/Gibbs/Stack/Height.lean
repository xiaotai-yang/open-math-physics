import Gibbs.Stack.Generate

/-! # Horizontal layers of a larger open cube -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

def lift (n : ℕ) (x : Site d) : Site (d+1) := Fin.cons (α:=fun _ => ℤ) (n : ℤ) x

def base (z : Site (d+1)) : Site d := fun i => z i.succ

@[simp] lemma height (n : ℕ) (x : Site d) : lift n x 0 = n := by simp [lift]
@[simp] lemma foot (n : ℕ) (x : Site d) : base (lift n x) = x := by
  funext i
  simp [base,lift]

def slice (d n : ℕ) : Site d ↪ Site (d+1) :=
  ⟨lift n,fun _ _ h => by simpa using congrArg base h⟩

lemma horizontal {u v : Site (d+1)} (h : Near r u v) : Near r (base u) (base v) :=
  fun i => h i.succ

lemma vertical {u v : Site (d+1)} (h : Near r (base u) (base v))
    (a : u 0 - r ≤ v 0) (b : v 0 ≤ u 0 + r) : Near r u v := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨a,b⟩
  | succ i => exact h i

lemma metric (d n : ℕ) : Metric (slice d n) := by
  intro x y r
  change Near r x y ↔ Near r (lift n x) (lift n y)
  constructor
  · intro v
    apply vertical
    · simpa using v
    · simp
    simp
  exact fun v => by simpa using horizontal v

lemma rise (x : Site d) (m n : ℕ) : Near n (lift m x) (lift (m+n) x) := by
  apply vertical
  · simp [near_self]
  · rw [height,height];omega
  rw [height,height];omega


end Gibbs.Stack
