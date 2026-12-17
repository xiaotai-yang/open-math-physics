import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Two estimates for analytic continuation on disks

The first estimate only needs a bound for the modulus on a real segment.
The second is for the logarithm of a partition function on a zero-free disk.
All inequalities for partition functions are stated with exponentials so they
also apply at a zero.
-/

noncomputable section
open Real Metric Set
open Complex.HadamardThreeLines
namespace Gibbs.Open3
variable {f : ℂ → ℂ} {a b r R M : ℝ}

/-- Lift a nonvanishing function on a disk, with a prescribed normalization.
No choice of a branch cut is needed. -/
theorem lift_disk (p : 0 < R) (h : DifferentiableOn ℂ f (ball 0 R))
    (n : ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, f z = f 0 * Complex.exp (g z) := by
  obtain ⟨g,e,t⟩ := ((h.deriv isOpen_ball).div h n).isExactOn_ball.with_val_at 0 0
  have k : DifferentiableOn ℂ g (ball 0 R) :=
    fun z i => (t z i).differentiableAt.differentiableWithinAt
  refine ⟨g,e,k,?_⟩
  let y := fun z => f z * Complex.exp (-g z)
  have d (z) (i : z ∈ ball (0 : ℂ) R) : HasDerivAt y 0 z := by
    have u := (h.differentiableAt (isOpen_ball.mem_nhds i)).hasDerivAt.mul
      (t z i).neg.cexp
    convert u using 1
    change 0 = deriv f z * Complex.exp (-g z) +
      f z * (Complex.exp (-g z) * -(deriv f z / f z))
    have nz := n z i
    field_simp
    ring
  intro z i
  have a := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (show DifferentiableOn ℂ y (ball 0 R) from
      fun w j => (d w j).differentiableAt.differentiableWithinAt)
    (fun w j => (d w j).deriv) i (mem_ball_self p)
  simpa only [y,e,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,
    ← div_eq_mul_inv,div_one,div_eq_iff (Complex.exp_ne_zero _)] using a

/-- A convenient strip version which keeps all the constants on the log scale. -/
theorem on_strip (p : 0 < R) (i : 0 ≤ r) (j : r ≤ R)
    (d : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ R → DifferentiableAt ℂ f z)
    (l : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ exp a)
    (u : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ R → ‖f z‖ ≤ exp b) :
    ‖f r‖ ≤ exp (a * (1 - r/R) + b * (r/R)) := by
  have e : DifferentiableOn ℂ f (verticalClosedStrip 0 R) :=
    fun w h => (d w h.1 h.2).differentiableWithinAt
  have c : DiffContOnCl ℂ f (verticalStrip 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rwa [verticalStrip, Complex.closure_preimage_re, closure_Ioo p.ne]
  have h : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 R) := by
    refine ⟨exp b,?_⟩
    rintro _ ⟨w,t,rfl⟩
    exact u w t.1 t.2
  rw [exp_add,exp_mul,exp_mul]
  simpa only [Complex.ofReal_re,sub_zero] using
    norm_le_interp_of_mem_verticalClosedStrip' (z := (r : ℂ)) (a := exp a) (b := exp b)
      p (show 0 ≤ (r : ℂ).re ∧ (r : ℂ).re ≤ R from ⟨i,j⟩) c h
      (fun w t => l w t) (fun w t => by
        change w.re = R at t
        exact u w (by rw [t]; exact p.le) t.le)

/-- Uniform Borel-Carathéodory bound on the smaller closed disk. -/
theorem smaller_disk (p : 0 < M) (i : 0 ≤ r) (j : r < R)
    (d : DifferentiableOn ℂ f (ball 0 R)) (e : f 0 = 0)
    (h : ∀ z ∈ ball (0 : ℂ) R, (f z).re ≤ M)
    (z : ℂ) (v : ‖z‖ ≤ r) :
    ‖f z‖ ≤ 2 * M * r / (R - r) := by
  apply (Complex.borelCaratheodory_zero p d h (i.trans_lt j)
    (mem_ball_zero_iff.mpr (v.trans_lt j)) e).trans
  gcongr
  exact sub_pos.mpr j

end Gibbs.Open3
