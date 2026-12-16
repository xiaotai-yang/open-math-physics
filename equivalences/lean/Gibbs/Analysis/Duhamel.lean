import Gibbs.Quantum.Flow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A comparison principle for two possibly different spaces

The auxiliary map can be a commutator, a conditional expectation defect,
or an inclusion into a larger system. Its failure to intertwine the
generators is the entire integrand in the derivative estimate.
-/
noncomputable section
open NormedSpace Set
namespace Gibbs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

lemma orbit_complex_deriv (L : X →L[ℂ] X) (x : X) (u : ℂ) :
    HasDerivAt (fun z : ℂ => exp (z • L) x) (L (exp (u • L) x)) u := by
  have h := (hasDerivAt_exp_smul_const' L u).clm_apply (hasDerivAt_const u x)
  simpa only [ContinuousLinearMap.mul_apply, map_zero, add_zero] using h

def defect (L : X →L[ℂ] X) (M : Y →L[ℂ] Y) (T : X →L[ℂ] Y) (x : X) :=
  T (L x) - M (T x)

lemma duhamel_complex_deriv (L : X →L[ℂ] X) (M : Y →L[ℂ] Y) (T : X →L[ℂ] Y)
    (x : X) (t u : ℂ) :
    HasDerivAt (fun z : ℂ => exp ((t-z) • M) (T (exp (z • L) x)))
      (exp ((t-u) • M) (defect L M T (exp (u • L) x))) u := by
  have f := (hasDerivAt_exp_smul_const M (t-u)).scomp u
    ((hasDerivAt_id' u).const_sub t)
  have g := T.hasFDerivAt.comp_hasDerivAt u (orbit_complex_deriv L x u)
  have h := f.clm_apply g
  simp only [Function.comp_def, neg_smul, one_smul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply] at h
  simpa only [defect, map_sub, sub_eq_neg_add, map_add, map_neg] using h

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma duhamel_deriv (L : X →L[ℂ] X) (M : Y →L[ℂ] Y) (T : X →L[ℂ] Y)
    (x : X) (t u : ℝ) :
    HasDerivAt (fun s : ℝ => evolution M (t-s) (T (evolution L s x)))
      (evolution M (t-u) (defect L M T (evolution L u x))) u := by
  have h := (duhamel_complex_deriv L M T x t u).scomp u Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
    evolution, Complex.ofReal_sub] using h

lemma orbit_deriv [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] (L : X →L[ℂ] X)
    (x : X) (u : ℝ) :
    HasDerivAt (fun s : ℝ => evolution L s x) (L (evolution L u x)) u := by
  have h := (orbit_complex_deriv L x u).scomp u Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
    evolution] using h

/- A scalar function with larger derivative bounds the change in the orbit. -/
omit [NormedSpace ℂ Y] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y] in
lemma norm_change {f g : ℝ → Y} {B b : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (df : ∀ s, HasDerivAt f (g s) s) (dB : ∀ s, HasDerivAt B (b s) s)
    (h : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ b s) :
    ‖f t - f 0‖ ≤ B t - B 0 := by
  have h' (s : ℝ) := (df s).sub_const (f 0)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => f s - f 0) (f' := g) (B := fun s => B s - B 0) (B' := b)
    (fun s _ => (h' s).continuousAt.continuousWithinAt)
    (fun s _ => (h' s).hasDerivWithinAt) (by simp)
    (fun s => (dB s).sub_const (B 0)) (fun s hs => h s (Ico_subset_Icc_self hs))
    (right_mem_Icc.mpr ht)

theorem duhamel_bound {L : X →L[ℂ] X} {M : Y →L[ℂ] Y} (T : X →L[ℂ] Y)
    (x : X) {t : ℝ} (ht : 0 ≤ t) {B b : ℝ → ℝ}
    (dB : ∀ s, HasDerivAt B (b s) s)
    (h : ∀ s ∈ Icc 0 t, ‖evolution M (t-s) (defect L M T (evolution L s x))‖ ≤ b s) :
    ‖T (evolution L t x) - evolution M t (T x)‖ ≤ B t - B 0 := by
  have e := norm_change ht (duhamel_deriv L M T x t) dB h
  simpa only [sub_self, sub_zero, evolution_zero, ContinuousLinearMap.one_apply] using e

end Gibbs
