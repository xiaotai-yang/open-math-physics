import Gibbs.Conditioning.Components
import Gibbs.Fourier.Logistic

/-!
# The relative-logarithm identity

For Hermitian X and Y with exp X = exp(Y/2) B exp(Y/2), the commutator
of X - Y is a probability average of time-evolved commutators of B. There
is no one-variable Hilbert transform and no small-spectral-gap hypothesis.
-/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Energy
open CKG
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Energy ι)

def slide (s : ℝ) (F : Op ι) := X.power s * F * X.power (-s)

lemma slide_sum {α : Type*} [Fintype α] (s : ℝ) (F : α → Op ι) :
    X.slide s (∑ i, F i) = ∑ i, X.slide s (F i) := by
  rw [slide,Finset.mul_sum,Finset.sum_mul]
  rfl

lemma rotate_sum {α : Type*} [Fintype α] (s : ℝ) (F : α → Op ι) :
    X.rotate s (∑ i, F i) = ∑ i, X.rotate s (F i) := by
  unfold rotate
  rw [map_sum]

lemma rotate_scalar (t : ℝ) (c : ℂ) (A : Op ι) :
    X.rotate t (c • A) = c • X.rotate t A := map_smul _ _ _

def shift (w : ℝ) (F : Op ι) :=
  (exp (-w/2):ℂ) • X.slide (1/2) F - (exp (w/2):ℂ) • X.slide (-(1/2)) F

lemma shift_piece (w : ℝ) (F : Op ι) (k : ι × ι) :
    X.shift w (X.piece k F) =
      ((2 * sinh ((X.freq k - w)/2):ℝ):ℂ) • X.piece k F := by
  rw [shift,slide,slide,power_piece,power_piece,smul_smul,smul_smul,← sub_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,← exp_add,← exp_add,
    Real.sinh_eq]
  congr 2
  rw [show -w/2 + 1/2 * X.freq k = (X.freq k - w)/2 by ring,
    show w/2 + -(1/2) * X.freq k = -((X.freq k - w)/2) by ring]
  ring

lemma shift_sum {α : Type*} [Fintype α] (w : ℝ) (F : α → Op ι) :
    X.shift w (∑ i, F i) = ∑ i, X.shift w (F i) := by
  simp only [shift,slide_sum,smul_sum,sum_sub_distrib]

lemma phases (w v t : ℝ) : phase w (-t) * phase v t = phase (v-w) t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shift_integral (w : ℝ) (F : Op ι) :
    let g := fun x => phase w (-(logistic x)) • X.rotate (logistic x) (X.shift w F)
    Integrable g onUnit ∧ (∫ x, g x ∂onUnit) = X.mat * F - F * X.mat - (w:ℂ) • F := by
  intro g
  let f := fun (k : ι × ι) x => phase (X.freq k - w) (logistic x) •
    (((2*sinh ((X.freq k - w)/2):ℝ):ℂ) • X.piece k F)
  have h : g = fun x => ∑ k, f k x := by
    funext x
    unfold g
    conv_lhs => arg 2; arg 3; arg 3; rw [← X.pieces F]
    rw [shift_sum,rotate_sum,smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [shift_piece,rotate_scalar,rotate_piece]
    unfold f
    rw [smul_comm (M := ℂ) _ (phase (X.freq k) _),smul_smul,phases]
  have fi (k) : Integrable (f k) onUnit := (logistic_integrable _).smul_const _
  rw [h]
  refine ⟨integrable_finset_sum _ fun k _ => fi k, ?_⟩
  rw [integral_finset_sum _ fun k _ => fi k]
  conv_rhs => rw [← X.pieces F, Finset.mul_sum, Finset.sum_mul, smul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold f
  erw [integral_smul_const, smul_smul, logistic_multiplier,bracket_piece, Complex.ofReal_sub, sub_smul]

end Gibbs.Energy
