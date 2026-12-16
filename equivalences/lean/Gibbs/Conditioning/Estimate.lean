import Gibbs.Conditioning.Sandwich
import Gibbs.Conditioning.Weight
import Gibbs.Quantum.Columns

/-!
# Locality of a change of logarithm

The estimate only uses short-time propagation for the original Hamiltonian.
The bath dimension and its Hamiltonian norm are absent.
-/
noncomputable section
open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma commutator_cost (B F : Op ι) : ‖B * F - F * B‖ ≤ 2 * ‖B‖ * ‖F‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le B F) (norm_mul_le F B)).trans
  exact le_of_eq (by ring)

namespace Energy.Sandwich
variable [Nonempty ι] {X Y : Energy ι} {B : Op ι} {ε : ℝ}

lemma amplification (p : X.Sandwich Y B) (he : 0 < ε)
    (hb : (B - (ε:ℂ) • (1:Op ι)).PosSemidef) :
    ‖X.cross Y‖ * ‖X.cross Y‖ ≤ ε⁻¹ := by
  have h := hb.mul_mul_conjTranspose_same (X.cross Y)
  rw [Matrix.mul_sub, Matrix.sub_mul,p.unit,Matrix.mul_smul,mul_one,Matrix.smul_mul] at h
  have m := psd_norm_mono
    (psd_real_smul he.le (posSemidef_self_mul_conjTranspose (X.cross Y))) h
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg he.le,norm_one] at m
  have k := Matrix.l2_opNorm_conjTranspose_mul_self (X.cross Y)ᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at k
  rw [k] at m
  rw [← one_div,le_div_iff₀ he,mul_comm]
  exact m

lemma control (p : X.Sandwich Y B) (he : 0 < ε)
    (hb : (B - (ε:ℂ) • (1:Op ι)).PosSemidef) (F : Op ι) (x : ℝ) :
    ‖X.transported Y B F x‖ ≤
      ε⁻¹ * ‖B * Y.rotate (-(logistic x)) F - Y.rotate (-(logistic x)) F * B‖ := by
  apply (X.rotate_norm _ _).trans
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (p.amplification he hb) (norm_nonneg _)

theorem locality (p : X.Sandwich Y B) (he : 0 < ε)
    {E : Op ι} (hp : E.PosSemidef) (b : B = E + (ε:ℂ) • (1:Op ι))
    {F : Op ι} {v s A : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (propagate : ∀ t, ‖E * Y.rotate t F - Y.rotate t F * E‖ ≤
      A * exp (-(1/2)*s) * exp (v*|t|)) :
    ‖(X.mat-Y.mat)*F - F*(X.mat-Y.mat)‖ ≤
      logCost * (ε⁻¹*A + ε⁻¹*(2*‖E‖*‖F‖)) * exp (-(Modes.reduced v)*s) := by
  have hb : (B - (ε:ℂ) • (1:Op ι)).PosSemidef := by rw [b,add_sub_cancel_right]; exact hp
  have k (x) := p.control he hb F x
  simp only [b,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,add_sub_add_right_eq_sub] at k
  rw [← (p.integral F).2,b]
  apply integral_bound hv hs (by positivity) (by positivity)
  · intro x
    apply (k x).trans
    have m := mul_le_mul_of_nonneg_left (propagate (-(logistic x))) (inv_pos.mpr he).le
    rw [abs_neg,← mul_assoc,← mul_assoc] at m
    exact m
  · intro x
    refine (k x).trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr he).le)
    exact (commutator_cost E _).trans
      (mul_le_mul_of_nonneg_left (Y.rotate_norm _ _) (by positivity))

end Energy.Sandwich
end Gibbs
