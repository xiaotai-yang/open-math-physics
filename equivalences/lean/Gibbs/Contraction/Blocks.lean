import Gibbs.Recovery.Bath

/-! # Two classical branches with potentially different bath sizes -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Flag

def both (A : Op μ) (B : Op κ) : Op (μ ⊕ κ) := fromBlocks A 0 0 B

variable (A C : Op μ) (B D : Op κ)

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] in
lemma both_add :
    both A B + both C D = both (A+C) (B+D) := by simp [both,fromBlocks_add]

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] in
lemma both_sub :
    both A B - both C D = both (A-C) (B-D) := by
  ext i j : 1
  cases i <;> cases j <;> simp [both]

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] in
lemma both_star : (both A B)ᴴ = both Aᴴ Bᴴ := by simp [both,fromBlocks_conjTranspose]

omit [DecidableEq μ] [DecidableEq κ] in
lemma both_mul : both A B * both C D = both (A*C) (B*D) := by
  simp [both,fromBlocks_multiply]

omit [Fintype μ] [Fintype κ] in
lemma both_one : both (1 : Op μ) (1 : Op κ) = 1 := fromBlocks_one

omit [DecidableEq μ] [DecidableEq κ] in
lemma both_trace : trace (both A B) = trace A + trace B := by
  rw [trace,Fintype.sum_sum_type]
  rfl

omit [Fintype μ] [Fintype κ] in
lemma both_diag (x : μ → ℂ) (y : κ → ℂ) :
    diagonal (Sum.elim x y) = both (diagonal x) (diagonal y) := by
  ext i j : 1
  cases i <;> cases j <;> simp [both,diagonal_apply]

lemma both_unit {A : Op μ} {B : Op κ} (a : A ∈ unitary (Op μ)) (b : B ∈ unitary (Op κ)) :
    both A B ∈ unitary (Op (μ ⊕ κ)) := by
  have l : Aᴴ * A = 1 := a.1
  have r : A * Aᴴ = 1 := a.2
  have s : Bᴴ * B = 1 := b.1
  have t : B * Bᴴ = 1 := b.2
  constructor <;> rw [star_eq_conjTranspose,both_star,both_mul] <;> simp [l,r,s,t,both_one]

def mark (μ κ : Type*) [DecidableEq μ] [DecidableEq κ] : Op (μ ⊕ κ) := both 1 (-1)

omit [Fintype μ] [Fintype κ] in
lemma mark_herm : (mark μ κ).IsHermitian := by
  rw [Matrix.IsHermitian,mark,both_star,conjTranspose_neg,conjTranspose_one,conjTranspose_one]

lemma mark_bound [Nonempty μ] : ‖mark μ κ‖ ≤ 1 := by
  have h : -1 ∈ unitary (Op κ) := by
    constructor <;> rw [star_neg,star_one,neg_mul_neg,one_mul]
  have u : mark μ κ ∈ unitary (Op (μ ⊕ κ)) := both_unit (one_mem _) h
  exact (CkgGap.opNorm_unitary u).le

end Flag
end Contraction
end Gibbs
