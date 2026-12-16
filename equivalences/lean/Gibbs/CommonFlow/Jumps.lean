import Gibbs.CommonFlow.Local

/-! # Finite jumps and their drift alone both generate contractions -/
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

variable {W : ι → Op μ}

omit [DecidableEq ι] in
theorem generator (j : Jumps L B W) (l : L 1 ≤ 0) : Good L := by
  refine ⟨⟨B,HasLoss.of_kraus W j⟩,?_,j.star⟩
  intro A
  rw [j.expand,←Matrix.nonneg_iff_posSemidef,sub_eq_add_neg]
  have y := (Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr l)).conjTranspose_mul_mul_same A
  rw [Matrix.mul_neg,Matrix.neg_mul] at y
  exact add_nonneg (sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg) y.nonneg

def drift (B : Op μ) := -(TraceDual.both Bᴴ 1 + TraceDual.both 1 B)

lemma drift_apply (B X : Op μ) : drift B X = -Bᴴ*X-X*B := by
  rw [drift,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    both_apply,both_apply,Matrix.mul_one,Matrix.one_mul,Matrix.neg_mul,neg_add,sub_eq_add_neg]

omit [DecidableEq ι] in
lemma alone (j : Jumps L B W) (l : L 1 = 0) : Good (drift B) := by
  apply generator (W:=fun _ : Empty => (0:Op μ)) (B:=B)
  · intro X
    simp [drift_apply]
  have h : (∑ i, (W i)ᴴ*W i) - Bᴴ - B = 0 := by
    simpa only [j (1:Op μ),Matrix.one_mul,Matrix.mul_one] using l
  rw [drift_apply,Matrix.one_mul,Matrix.mul_one]
  have z := sum_nonneg (s:=univ) fun i _ => (posSemidef_conjTranspose_mul_self (W i)).nonneg
  rw [←neg_nonneg,neg_sub,sub_neg_eq_add,add_comm]
  rw [←sub_add_eq_sub_sub,sub_eq_zero] at h
  rwa [←h]

end Gibbs.CommonFlow
