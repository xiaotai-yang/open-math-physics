import Gibbs.Fourier.DriftIntegral

/-!
# Comparing two exact seeds in a common matrix algebra

The only input is a weighted bound on the difference of the two real-time
signals. The output is an operator norm bound, uniform in spectator systems.
-/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG.Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Modes ι} {B : ℝ}

def UnitBound (X : Modes ι) := ∀ t, ‖X.signal t‖ ≤ 1
def Close (X Y : Modes ι) (B : ℝ) :=
  ∀ t, ‖X.signal t - Y.signal t‖ ≤ B * exp |t|

lemma UnitBound.shift (p : X.UnitBound) (a t : ℝ) : (X.shifted a t).UnitBound := by
  intro u
  rw [shifted_norm]
  exact p _

def colCost : ℝ := √(moment 1)
def lossCost := exp (1/8) * 2 * colCost * ∫ x, envelope x ∂onUnit
def seedCost := 2 * colCost + 2 * lossCost

lemma colCost_pos : 0 < colCost := sqrt_pos.mpr (moment_pos _)

lemma lossCost_nonneg : 0 ≤ lossCost := by
  have p : 0 ≤ ∫ x, envelope x ∂onUnit := integral_nonneg (fun _ => envelope_nonneg _)
  have := colCost_pos
  unfold lossCost
  positivity

lemma seedCost_pos : 0 < seedCost := by
  have := colCost_pos
  have := lossCost_nonneg
  unfold seedCost
  positivity

lemma Close.diagonal (p : Close X Y B) :
    ‖pair overlap (X.minus Y) (X.minus Y) 1‖ ≤ (colCost * B)^2 := by
  rw [mul_pow, colCost, sq_sqrt (moment_pos _).le, mul_comm]
  exact (X.minus Y).growth_diagonal (v := 1) fun t => by
    rw [one_mul, signal_minus]
    exact p t

lemma Close.shift (p : Close X Y B) (hB : 0 ≤ B) (a t : ℝ) :
    Close (X.shifted a t) (Y.shifted a t) (B * exp |t|) := by
  intro u
  rw [signal_shifted, signal_shifted, ← smul_sub, norm_smul, phase_norm, one_mul]
  apply (p (u+t)).trans
  rw [mul_assoc, ← exp_add, add_comm |t|]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_add_le _ _)) hB

lemma mixed_difference {U V : Modes ι} (hB : 0 ≤ B)
    (p : UnitBound U) (q : UnitBound Y) (x : Close X U B) (y : Close Y V B) (A : Op ι) :
    ‖pair coeff X Y A - pair coeff U V A‖ ≤ 2 * colCost * B * ‖A‖ := by
  have c := mul_nonneg colCost_pos.le hB
  rw [pair_diff]
  apply (norm_add_le _ _).trans
  apply (add_le_add (pair_bound _ _ c zero_le_one x.diagonal (bounded_diagonal Y q) A)
    (pair_bound _ _ zero_le_one c (bounded_diagonal U p) y.diagonal A)).trans
  exact le_of_eq (by ring)

lemma integrand_difference [Nonempty ι] (hB : 0 ≤ B) (p : UnitBound X)
    (q : UnitBound Y) (h : Close X Y B) (x : ℝ) :
    ‖X.integrandLoss x - Y.integrandLoss x‖ ≤
      exp (1/8) * 2 * colCost * B * envelope x := by
  have w := weight_pos x
  rw [integrandLoss, integrandLoss, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have a := mixed_difference (mul_nonneg hB (exp_nonneg |clock x|))
    (q.shift (-1/2) (clock x)) (p.shift (1/2) (clock x))
    (h.shift hB _ _) (h.shift hB _ _) 1
  rw [norm_one] at a
  apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ exp (1/8)*weight x)).trans
  have d := colCost_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (envelope_bound x)
    (by positivity : 0 ≤ exp (1/8) * 2 * colCost * B))
  exact le_of_eq (by ring)

lemma loss_difference [Nonempty ι] (hB : 0 ≤ B) (p : UnitBound X)
    (q : UnitBound Y) (h : Close X Y B) : ‖X.loss - Y.loss‖ ≤ lossCost * B := by
  rw [← X.loss_integral.2, ← Y.loss_integral.2, ← integral_sub X.loss_integral.1 Y.loss_integral.1]
  apply (norm_integral_le_of_norm_le (envelope_finite.const_mul
    (exp (1/8) * 2 * colCost * B)) (ae_of_all _ (integrand_difference hB p q h))).trans
  rw [integral_const_mul, lossCost]
  exact le_of_eq (by ring)

theorem action_difference [Nonempty ι] (hB : 0 ≤ B) (p : UnitBound X)
    (q : UnitBound Y) (h : Close X Y B) (A : Op ι) :
    ‖X.action A - Y.action A‖ ≤ seedCost * B * ‖A‖ := by
  have a := mixed_difference hB q p h h A
  have b := loss_difference hB p q h
  have c : ‖(X.loss - Y.loss)ᴴ * A‖ ≤ lossCost * B * ‖A‖ := by
    apply (norm_mul_le _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  have e : ‖A * (X.loss - Y.loss)‖ ≤ ‖A‖ * (lossCost * B) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  have z : X.action A - Y.action A =
      (pair coeff X X A - pair coeff Y Y A) - (X.loss - Y.loss)ᴴ * A -
        A * (X.loss - Y.loss) := by
    rw [action, action, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [z]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add a c)) e).trans
  exact le_of_eq (by unfold seedCost; ring)

end Gibbs.CKG.Modes
