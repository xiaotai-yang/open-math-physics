import Magnets.AxisOrder.Model

/-! # Reward for prescribed walls and price of deleting affected tests -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
  {I E : Finset ι} {L J : Finset κ} {j : κ} {w : ℝ}

namespace Model
variable (M : Model F E L D)

omit [DecidableEq ι] in
lemma reward (h : I ⊆ E) (v : J ⊆ L) (b : 0 ≤ w) (r : 0 ≤ g)
    (p : Bright F X) :
    w * I.card * tr X ≤ tr (M.part I J w g * X) := by
  have a : I.card * tr X ≤ ∑ i ∈ I, tr (M.pin i * X) := by
    rw [←nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i m => M.pin_lower i (h m) p
  have y := ((Bright.sum J fun i m => M.jump_ok i (v m)).scale r).mul p
  rw [part,Matrix.add_mul,tr_add,Matrix.smul_mul]
  refine le_trans ?_ (le_add_of_nonneg_right y.trace)
  rw [show tr ((w:ℂ) • ((∑ i ∈ I, M.pin i) * X)) = w * tr ((∑ i ∈ I, M.pin i) * X)
    from by erw [Complex.coe_smul,tr_scale],Finset.sum_mul,tr_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left a b

omit [DecidableEq ι] in
lemma selected (h : I ⊆ E) (X Y : Op μ) (w g : ℝ) :
    tr (M.mask I * M.part I (M.hit I) w g * X * Y) =
      g * ∑ j ∈ M.hit I, tr (M.mask I * M.jump j * X * Y) := by
  rw [part,Matrix.mul_add,Matrix.mul_smul,Finset.mul_sum,sum_eq_zero (M.killed I h),
    smul_zero,zero_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  erw [Complex.coe_smul,tr_scale,tr_sum]

lemma price (u : 0 < q) (b : q ≤ 1) (v : q ≤ r) {U : Finset ι}
    (i : U ⊆ I) (l : (I \ U).card ≤ D) :
    q^D * r^U.card ≤ r^I.card := by
  conv_rhs => rw [←card_sdiff_add_card_eq_card i,pow_add]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one u.le b l).trans (pow_le_pow_left₀ u.le v _))
    (pow_nonneg (u.le.trans v) _)

end Model
end Magnets.AxisOrder
