import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Hadamard
import Gibbs.Insertion.Circle

/-! # A symmetric analytic form is accretive on the strip -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}

open Complex.HadamardThreeLines

def OnStrip (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ C

lemma positive (d : Differentiable ℂ f) (u : OnStrip f)
    (s : ∀ z, f (1-z) = f z) (o : ∀ z : ℂ, z.re = 0 → 0 ≤ (f z).re)
    (h : 0 ≤ z.re) (k : z.re ≤ 1) : 0 ≤ (f z).re := by
  obtain ⟨C,g⟩ := u
  let G := fun w => Complex.exp (-f w)
  have e (w : ℂ) : ‖G w‖ = exp (-(f w).re) := by simp only [G,Complex.norm_exp,Complex.neg_re]
  have b : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
    refine ⟨exp C,?_⟩
    rintro _ ⟨w,⟨a,l⟩,rfl⟩
    rw [Function.comp_apply,e]
    exact exp_le_exp.mpr ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (g w a l)))
  have left (w : ℂ) (a : w.re = 0) : ‖G w‖ ≤ 1 := by
    rw [e]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (o w a))
  have right (w : ℂ) (a : w.re = 1) : ‖G w‖ ≤ 1 := by
    have v := left (1-w) (by simp [a])
    simpa only [G,s] using v
  have l : Differentiable ℂ G := d.neg.cexp
  have m := norm_le_interp_of_mem_verticalClosedStrip₀₁' G (z := z)
    ⟨h,k⟩ l.diffContOnCl b left right
  rw [e,one_rpow,one_rpow,mul_one,exp_le_one_iff] at m
  exact neg_nonpos.mp m

end Gibbs.Endpoint
