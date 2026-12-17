import Magnets.Lee.Tensor

/-!
# The two-variable contraction inequality

We only need the ratio of the constant term to the mixed coefficient.
The parallelogram identity proves the estimate without locating the roots
of a quadratic or using a limit theorem for zeros.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}

open Filter Topology

lemma disk_linear {a b : ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → a + z*b ≠ 0) : ‖b‖ ≤ ‖a‖ := by
  by_contra! u
  have k := (norm_nonneg a).trans_lt u
  have p : ‖-a/b‖ < 1 := by rwa [norm_div,norm_neg,div_lt_one k]
  exact h _ p (by rw [div_mul_cancel₀ _ (norm_pos_iff.mp k),add_neg_cancel])

lemma edge_limit {f g : ℝ → ℝ} (p : Continuous f) (q : Continuous g)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, f t ≤ g t) : f 1 ≤ g 1 :=
  le_of_tendsto_of_tendsto (p.continuousWithinAt (s:=Set.Iio 1))
    q.continuousWithinAt (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) e)

lemma disk_edge {A B C D : ℂ} (h : ∀ w : ℂ, ‖w‖ < 1 → ‖B+w*D‖ ≤ ‖A+w*C‖)
    {z : ℂ} (w : ‖z‖ = 1) : ‖B+z*D‖ ≤ ‖A+z*C‖ := by
  have p := edge_limit (f:=fun t => ‖B+((t:ℂ)*z)*D‖)
    (g:=fun t => ‖A+((t:ℂ)*z)*C‖) (by fun_prop) (by fun_prop)
    (fun t m => h _ (by rw [norm_mul,w,mul_one,Complex.norm_real,norm_of_nonneg m.1.le];exact m.2))
  simpa only [Complex.ofReal_one,one_mul] using p

lemma disk_row {A B C D : ℂ} (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
    A+w*C+z*(B+w*D) ≠ 0) :
    ‖B‖^2 + ‖D‖^2 ≤ ‖A‖^2 + ‖C‖^2 := by
  have p (w : ℂ) (k : ‖w‖ < 1) := disk_linear (fun z j => h z w j k)
  have g := disk_edge p (norm_one (α:=ℂ))
  have l := disk_edge p (by simp : ‖(-1:ℂ)‖ = 1)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at g l
  have u := add_le_add (pow_le_pow_left₀ (norm_nonneg _) g 2)
    (pow_le_pow_left₀ (norm_nonneg _) l 2)
  rw [parallelogram_law_with_norm ℂ,parallelogram_law_with_norm ℂ] at u
  linarith

theorem disk_corner {A B C D : ℂ} (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
    A+w*C+z*(B+w*D) ≠ 0) : ‖D‖ ≤ ‖A‖ := by
  have p := disk_row h
  have q := disk_row (A:=A) (B:=C) (C:=B) (D:=D)
    (fun z w i j => by rw [show A+w*B+z*(C+w*D)=A+z*C+w*(B+z*D) by ring];exact h w z j i)
  nlinarith only [p,q,norm_nonneg D,norm_nonneg A]

end Magnets.Lee
