import JointAreaLaws.Plane.Lead

/-! A lower bound at arbitrary interior locations of the same tridiagonal chain. The current through a cut is conserved. Starting at the remote boundary we obtain a positive backwards recurrence. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {u : ℕ → ℝ} {z : ℕ → ℂ} {a : ℂ} {n k j : ℕ}

def weight (a : ℂ) (z : ℕ → ℂ) (j : ℕ) := (-(a^(j+1)) * z j).re

structure Column (n : ℕ) (u : ℕ → ℝ) (a : ℂ) (z : ℕ → ℂ) : Prop where
  phase : a^2 = -1
  positive : ∀ i,0 < u i
  start : z 1 - a*(u 0:ℂ)*z 0 = 1
  next : ∀ j,j < n → z (j+2) = a*(u (j+1):ℂ)*z (j+1) - z j
  stop : z (n+1) = 0

namespace Column
variable (h : Column n u a z)
include h

theorem conserved (hj : j ≤ n) :
    continuant u j * weight a z (j+1) + continuant u (j+1) * weight a z j = 1 := by
  have ht := Plane.transfer h.phase h.start h.next j hj
  have he : (continuant u j:ℂ)*(-(a^(j+1+1)) * z (j+1)) +
      (continuant u (j+1):ℂ)*(-(a^(j+1)) * z j) = 1 := by
    rw [Nat.add_assoc,pow_add a j (1+1),h.phase,pow_succ];linear_combination ht
  simpa only [weight,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.one_re] using congrArg Complex.re he

theorem backwards (hj : j < n) :
    weight a z j = u (j+1)*weight a z (j+1)+weight a z (j+2) := by
  have ht : -(a^(j+1))*z j =
      (u (j+1):ℂ)*(-(a^(j+1+1))*z (j+1)) + -(a^(j+2+1))*z (j+2) := by
    rw [show j+2+1=j+1+2 by omega,pow_add a (j+1) 2,h.phase,h.next j hj,pow_succ a (j+1)];ring
  simpa only [weight,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using congrArg Complex.re ht

theorem nonneg (hj : j ≤ n+1) : 0 ≤ weight a z j := by
  have hl : weight a z (n+1) = 0 := by rw [weight,h.stop];simp
  by_cases he : j ≤ n
  · have hh : 0 ≤ weight a z n := by
      have hp := h.conserved le_rfl
      rw [hl,mul_zero,zero_add] at hp
      exact nonneg_of_mul_nonneg_right (hp.ge.trans' zero_le_one) (cont_pos h.positive _)
    have hi : 0 ≤ weight a z j ∧ 0 ≤ weight a z (j+1) := by
      clear hj
      induction he using Nat.decreasingInduction with
      | self => exact ⟨hh,hl.ge⟩
      | of_succ j hj ih =>
        exact ⟨(add_nonneg (mul_nonneg (h.positive _).le ih.1) ih.2).trans_eq (h.backwards hj).symm,ih.1⟩
    exact hi.1
  rw [show j=n+1 by omega,hl]

theorem lower (hj : j < n) :
    exp (-(∑ i ∈ range (j+1),u i)) / (1+(u (j+1))⁻¹) ≤ weight a z j := by
  have hn := h.nonneg (show j ≤ n+1 by omega)
  have hp := h.nonneg (show j+1 ≤ n+1 by omega)
  have hi : weight a z (j+1) ≤ (u (j+1))⁻¹ * weight a z j := by
    rw [le_inv_mul_iff₀ (h.positive _)]
    exact le_trans (le_add_of_nonneg_right (h.nonneg (j := j+2) (by omega)))
      (h.backwards hj).symm.le
  let D := exp (∑ i ∈ range (j+1),u i)
  have hd : 0 < D := exp_pos _
  have he : continuant u (j+1) ≤ D := cont_upper h.positive _
  have he' : continuant u j ≤ D :=
    (cont_upper h.positive j).trans (exp_le_exp.mpr (by
      rw [sum_range_succ];exact le_add_of_nonneg_right (h.positive _).le))
  have hv : 1 ≤ D * (weight a z j * (1+(u (j+1))⁻¹)) := by
    calc
      _ = _ := (h.conserved hj.le).symm
      _ ≤ D*((u (j+1))⁻¹*weight a z j) + D*weight a z j :=
        add_le_add (mul_le_mul he' hi hp hd.le) (mul_le_mul_of_nonneg_right he hn)
      _ = _ := by ring
  have hu := h.positive (j+1)
  rw [exp_neg,div_le_iff₀ (by positivity),← one_div,div_le_iff₀' hd]
  exact hv

theorem phase_at (hk : j = 4*k+1) : weight a z j = (z j).re := by
  have hf : a^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,h.phase];norm_num
  rw [weight,hk,Nat.add_assoc,pow_add a, pow_mul,hf,one_pow,one_mul,h.phase,neg_neg,one_mul]

end Column


end JointAreaLaws.Ray
