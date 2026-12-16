import Gibbs.Ensemble.Reset

/-! # A telescoping proof of the product entropy bound -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {E : ι → Generator μ} {s : Finset ι} {P : Generator μ} {i : ι}

omit [Fintype ι] in
lemma Product.extend (m : Product E s P) (k : Reset (E i)) (a : ∀ j, Commute (E i) (E j))
    (u : i ∉ s) : Product E (insert i s) (P * E i) := by
  refine ⟨m.valid.comp k (m.comm i),fun j => (m.comm j).mul_left (a j),?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rw [mul_assoc,k.idem]
    rw [mul_assoc,(a j).eq,←mul_assoc,m.fixes j h]
  · intro σ g
    exact (m.stationary σ (fun j h => g j (mem_insert_of_mem h))).comp
      (g i (mem_insert_self _ _))
  intro ρ τ v
  obtain ⟨σ,f,b⟩ := m.loss ρ τ v
  obtain ⟨υ,h⟩ := k.output σ
  have j := after m.valid.toProcesses k (m.comm i) f (v i) h
  refine ⟨υ,f.comp h,?_⟩
  rw [sum_insert u]
  linarith only [j,b]

omit [Fintype ι] [DecidableEq ι] in
theorem product (k : ∀ i, Reset (E i)) (c : ∀ i j, Commute (E i) (E j)) (s : Finset ι) :
    ∃ P, Product E s P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Product.identity E⟩
  | @insert i s u z =>
    obtain ⟨P,m⟩ := z
    exact ⟨_,m.extend (k i) (c i) u⟩

end Gibbs.Ensemble
