import Gibbs.LocalAverage.Counting
import Gibbs.Readout.Signal

/-! # Block observables of a bounded field -/
noncomputable section
open Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalAverage
open CkgGap Rotation Detector Response
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {H : Sample d} {η : ℝ}
  {F : Site d → Op H.Space} {ρ : State μ}

def block (r : ℕ) (U : Site d → Op μ) (x : Site d) : Op μ :=
  (((vol d r)⁻¹:ℝ):ℂ) • ∑ y ∈ ball x r, U y

lemma wt_block (ρ : State μ) (U : Site d → Op μ) (r : ℕ) (x : Site d) :
    wt ρ (block r U x) = av r (fun y => wt ρ (U y)) x := by
  rw [block,wt,State.mean_smul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,av,div_eq_inv_mul]
  simp only [wt,State.mean,Finset.mul_sum,trace_sum,Complex.re_sum]

lemma norm_block (U : Site d → Op μ) (r : ℕ) (x : Site d) :
    ‖block r U x‖ ≤ av r (fun y => ‖U y‖) x := by
  have p := vol_pos d r
  rw [block,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),av,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

lemma right (U : Site d → Op μ) (r : ℕ) (x : Site d) (A : Op μ) :
    brack A (block r U x) = block r (fun y => brack A (U y)) x := by
  simp only [block,map_smul,map_sum]

lemma left (U : Site d → Op μ) (r : ℕ) (x : Site d) (A : Op μ) :
    brack (block r U x) A = block r (fun y => brack (U y) A) x := by
  simp only [block,brack_apply,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,
    Finset.mul_sum,smul_sub,sum_sub_distrib]

structure Probe (H : Sample d) (s : ℕ) (η : ℝ) (F : Site d → Op H.Space) : Prop where
  pos : ∀ y, (F y).PosSemidef
  small : ∀ y, ‖F y‖ ≤ 1
  support : ∀ y, Supported (patch H.sites s y) (F y)
  low : ∀ y, wt H.target (F y) ≤ η

lemma Probe.positive (h : Probe H s η F) (σ : State H.Space) (y : Site d) :
    0 ≤ wt σ (F y) :=
  (Complex.nonneg_iff.mp (σ.mean_nonneg (h.pos y))).1

lemma Probe.psd (h : Probe H s η F) (r : ℕ) (x : Site d) :
    (block r F x).PosSemidef := by
  apply PosSemidef.smul _ (by exact_mod_cast (inv_nonneg.mpr (vol_pos d r).le))
  exact posSemidef_sum _ fun y _ => h.pos y

lemma Probe.norm (h : Probe H s η F) (r : ℕ) (x : Site d) :
    ‖block r F x‖ ≤ 1 :=
  (norm_block _ _ _).trans (LocalAverage.bound fun y _ => h.small y)

lemma Probe.rare (h : Probe H s η F) (r : ℕ) (x : Site d) :
    wt H.target (block r F x) ≤ η := by
  rw [wt_block]
  exact LocalAverage.bound fun y _ => h.low y

end Gibbs.LocalAverage
