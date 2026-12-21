import JointAreaLaws.Plane.Modes

/-! At the chosen end-to-end entry every pole contributes with the
same sign. A lower bound at the first pole therefore suffices. -/
noncomputable section
namespace JointAreaLaws.Plane
open Real Gibbs Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem frequency_pos (k : ℕ) : 0 < frequency k := by unfold frequency;positivity

theorem first_pole (H : Energy I) (i j : I) (hne : i ≠ j)
    (h : ∀ r : ℝ, r ≠ 0 → 0 ≤ (kernel H (pole r) i j).re) :
    2 * (kernel H (pole (-π)) i j).re ≤
      -(kernel H (fun x => (fermion x:ℂ)) i j).re := by
  let w (a : I) := H.U i a * H.Uᴴ a j
  have hf (a : I) := (fermi_series (H.E a)).mul_right (w a)
  have ht := hasSum_sum (s := univ) (fun a _ => hf a)
  have he (k : ℕ) :
      ∑ a, pairedPole (H.E a) k * w a =
      2*kernel H (pole (frequency k)) i j + 2*kernel H (pole (-frequency (k+1))) i j := by
    simp only [pairedPole,kernel,w,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have hr : 0 ≤ (∑ a, (1-(fermion (H.E a):ℂ)-2*pole (-π) (H.E a)) * w a).re := by
    apply (Complex.hasSum_re ht).nonneg
    intro k
    rw [he,Complex.add_re,Complex.mul_re,Complex.mul_re]
    norm_num
    linarith [h _ (frequency_pos k).ne',h _ (neg_ne_zero.mpr (frequency_pos (k+1)).ne')]
  simp only [w,sub_mul,one_mul,mul_assoc (2:ℂ),sum_sub_distrib,← mul_sum,
    kernel_one,if_neg hne] at hr
  rw [Complex.sub_re,Complex.sub_re,Complex.mul_re,show (2:ℂ).re=2 from rfl,
    show (2:ℂ).im=0 from rfl,zero_mul,sub_zero,Complex.zero_re] at hr
  unfold kernel
  linarith

end JointAreaLaws.Plane
