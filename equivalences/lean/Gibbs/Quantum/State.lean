import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Finite quantum states in arbitrary spectral frames

All matrices are complex and all norms on operators are Euclidean operator norms.
A state comes with a diagonalization. Every positive trace-one matrix has such a
presentation. Its matrix functions are independent of the choice of frame.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs

abbrev Op (ι : Type*) := Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A spectral frame, with zero eigenvalues allowed. -/
structure State (ι : Type*) [Fintype ι] [DecidableEq ι] where
  U : Op ι
  unit : U ∈ unitary (Op ι)
  p : ι → ℝ
  pos : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

namespace State

variable (ρ σ : State ι)

@[simp] lemma star_mul_U : ρ.Uᴴ * ρ.U = 1 := ρ.unit.1
@[simp] lemma U_mul_star : ρ.U * ρ.Uᴴ = 1 := ρ.unit.2

/-- The functional calculus in this frame. -/
def eval (f : ℝ → ℝ) : Op ι := ρ.U * diagonal (fun i => (f (ρ.p i) : ℂ)) * ρ.Uᴴ

def mat : Op ι := ρ.eval id

def mean (A : Op ι) : ℂ := (ρ.mat * A).trace

def Faithful : Prop := ∀ i, 0 < ρ.p i

lemma prob_le_one (i : ι) : ρ.p i ≤ 1 := by
  rw [← ρ.sum]
  exact single_le_sum (f := ρ.p) (fun j _ => ρ.pos j) (mem_univ i)

lemma psd : ρ.mat.PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  exact Complex.nonneg_iff.mpr ⟨ρ.pos i, rfl⟩

lemma trace_eval (f : ℝ → ℝ) : (ρ.eval f).trace = ↑(∑ i, f (ρ.p i)) := by
  rw [eval, trace_mul_cycle, star_mul_U, one_mul, trace_diagonal, Complex.ofReal_sum]

@[simp] lemma trace_mat : ρ.mat.trace = 1 := by
  rw [mat, trace_eval]
  simp [ρ.sum]

/-- Choose a frame for an arbitrary density matrix. -/
def ofMatrix (A : Op ι) (h : A.PosSemidef) (htr : A.trace = 1) : State ι where
  U := h.isHermitian.eigenvectorUnitary
  unit := h.isHermitian.eigenvectorUnitary.property
  p := h.isHermitian.eigenvalues
  pos := h.eigenvalues_nonneg
  sum := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← htr, h.isHermitian.trace_eq_sum_eigenvalues]
    rfl

@[simp] lemma ofMatrix_mat (A : Op ι) (h : A.PosSemidef) (htr : A.trace = 1) :
    (ofMatrix A h htr).mat = A :=
  h.isHermitian.spectral_theorem.symm

/-- The two eigenbases are allowed to be unrelated. -/
def overlap : Op ι := ρ.Uᴴ * σ.U

lemma eval_overlap (f : ℝ → ℝ) :
    ρ.Uᴴ * (ρ.eval f * σ.U) =
      diagonal (fun i => (f (ρ.p i) : ℂ)) * ρ.overlap σ := by
  unfold eval overlap
  simp only [← Matrix.mul_assoc, star_mul_U, one_mul]

lemma overlap_eval (f : ℝ → ℝ) :
    ρ.Uᴴ * (σ.eval f * σ.U) =
      ρ.overlap σ * diagonal (fun j => (f (σ.p j) : ℂ)) := by
  unfold eval overlap
  simp only [Matrix.mul_assoc, star_mul_U, mul_one]

lemma eval_congr (h : ρ.mat = σ.mat) (f : ℝ → ℝ) : ρ.eval f = σ.eval f := by
  have e : ρ.Uᴴ * (ρ.eval f * σ.U) = ρ.Uᴴ * (σ.eval f * σ.U) := by
    rw [eval_overlap, overlap_eval]
    have k := congrArg (fun M => ρ.Uᴴ * (M * σ.U)) h
    change ρ.Uᴴ * (ρ.eval id * σ.U) = ρ.Uᴴ * (σ.eval id * σ.U) at k
    rw [eval_overlap, overlap_eval] at k
    ext i j : 1
    have b := congrArg (fun M => M i j) k
    simp only [diagonal_mul, mul_diagonal, id] at b ⊢
    by_cases hz : ρ.overlap σ i j = 0
    · simp [hz]
    · rw [mul_comm (ρ.overlap σ i j)] at b ⊢
      rw [Complex.ofReal_injective (mul_right_cancel₀ hz b)]
  have t := congrArg (fun M => ρ.U * M * σ.Uᴴ) e
  simp only [← Matrix.mul_assoc, U_mul_star, one_mul] at t
  simpa only [Matrix.mul_assoc, U_mul_star, mul_one] using t

end State
end Gibbs
