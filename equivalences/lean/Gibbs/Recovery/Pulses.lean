import Gibbs.Recovery.Tests

/-! # Conjugating a commutator and testing a pulse -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

lemma turn_after (u : U ∈ unitary (Op μ)) (V : Op μ) (X : Col μ α) :
    turn α U (turn α V X) = turn α (U*V*Uᴴ) (turn α U X) := by
  funext i
  simp only [turn_apply,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have e : Uᴴ * U = 1 := u.1
  simp only [← Matrix.mul_assoc Uᴴ U, e, one_mul]

lemma turn_neg (V : Op μ) (X : Col μ α) :
    turn α (-V) X = turn α V X := by
  funext i
  rw [turn_apply,turn_apply,conjTranspose_neg,neg_mul,neg_mul_neg]

lemma turn_motion (u : U ∈ unitary (Op μ)) (H : Op μ) (X : Col μ α) :
    turn α U (motion α H X) = motion α (U*H*Uᴴ) (turn α U X) := by
  funext i
  have e : Uᴴ * U = 1 := u.1
  simp only [turn_apply,motion_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Uᴴ U,e,one_mul]

lemma motion_neg (α : Type*) [Fintype α] (H : Op μ) :
    motion α (-H) = -motion α H := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [ContinuousLinearMap.neg_apply,Pi.neg_apply,motion_apply,motion_apply,neg_mul,mul_neg,
    ← neg_sub', smul_neg]

lemma motion_zero (α : Type*) [Fintype α] : motion α (0 : Op μ) = 0 := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [ContinuousLinearMap.zero_apply,Pi.zero_apply,motion_apply,mul_zero,zero_mul,sub_zero,
    smul_zero]

lemma motion_add (α : Type*) [Fintype α] (H K : Op μ) :
    motion α (H+K) = motion α H + motion α K := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [ContinuousLinearMap.add_apply,Pi.add_apply,motion_apply,motion_apply,motion_apply,
    Matrix.add_mul,Matrix.mul_add,add_sub_add_comm,smul_add]

omit [DecidableEq ι] in
lemma motion_sum (α : Type*) [Fintype α] (Q : ι → Op μ) (a : ι → ℝ) :
    motion α (∑ i, (a i:ℂ) • Q i) = ∑ i, (a i:ℂ) • motion α (Q i) := by
  apply ContinuousLinearMap.ext
  intro X
  funext i
  rw [ContinuousLinearMap.sum_apply, Finset.sum_apply, motion_apply,Finset.sum_mul,Finset.mul_sum,
    ← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_apply,Pi.smul_apply,motion_apply,Matrix.smul_mul,
    Matrix.mul_smul,← smul_sub,smul_comm]

lemma turn_test (u : U ∈ unitary (Op μ)) (h : U.IsHermitian) (X : Col μ α) :
    motion α U X = (-Complex.I) • left α U ((turn α U-1) X) := by
  funext i
  have k : U * U = 1 := by simpa only [h.eq] using (show Uᴴ * U = 1 from u.1)
  rw [motion_apply,Pi.smul_apply,left_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,Pi.sub_apply, turn_apply,h.eq, Matrix.mul_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, one_mul,neg_smul,← smul_neg,neg_sub]

lemma UnitaryMoves.charge [Nonempty μ] {D : Moves (Col μ α)} (m : UnitaryMoves D)
    {t : ℝ} {φ : Probe (Col μ α)} (b : Back D (Tests α e) t φ)
    (u : U ∈ unitary (Op μ)) (h : U.IsHermitian) (X : Col μ α) :
    ∃ ψ, Back D (Tests α e) t ψ ∧ ‖φ (motion α U X)‖ ≤ ‖ψ ((turn α U-1) X)‖ := by
  have k : ‖U‖ ≤ 1 := by
    simpa only [mul_one,norm_one] using (CStarRing.norm_mem_unitary_mul 1 u).le
  refine ⟨_,m.test b k,?_⟩
  rw [turn_test u h, map_smul,norm_smul,norm_neg,Complex.norm_I,one_mul,
    ContinuousLinearMap.comp_apply]

end Recovery
end Gibbs
