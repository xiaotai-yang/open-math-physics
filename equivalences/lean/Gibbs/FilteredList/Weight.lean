import Gibbs.FilteredList.Bound

/-! # One summable weight shared by both orientations -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

def coeff (x : Site d) (q : ℕ) (K : ℝ) (i : ↥Λ × ι) :=
  (K^2)⁻¹ * Weight.w (q+q) x i.1.val

lemma coeff_pos (p : 0 < K) (x : Site d) (q : ℕ) (i : ↥Λ × ι) :
    0 < coeff x q K i := mul_pos (inv_pos.mpr (sq_pos_of_pos p)) (Weight.w_pos _ _ _)

lemma coeff_eq (x : Site d) (q : ℕ) (K : ℝ) (i : ↥Λ × ι) :
    coeff x q K i = ((K*Weight.width x i.1.val^q)^2)⁻¹ := by
  rw [coeff,Weight.w,mul_pow,mul_inv,pow_add,sq (Weight.width _ _ ^ q)]

lemma cover (B : Bins r δ) (H : Sample d) (x : Site d) (q : ℕ) (K T : ℝ) :
    Covers (list B T H) (coeff x q K) (Trim.test H T) x q K :=
  fun z j => ⟨(z,j,false,none),rfl,coeff_eq x q K _⟩

variable [Fintype ι]

lemma total (Λ : Region d) (ι : Type) [Fintype ι] (x : Site d) (g : Weight.step d ≤ q+q)
    (K : ℝ) :
    (∑ i : ↥Λ × ι, coeff x q K i) ≤ (K^2)⁻¹ * (Fintype.card ι * Weight.budget d) := by
  rw [Fintype.sum_prod_type]
  simp only [coeff,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [mul_left_comm]
  have u := (sum_le_sum (s := (univ : Finset ↥Λ))
    (fun i _ => Weight.w_le g x i.val)).trans (Weight.row Λ x)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity)

end Gibbs.FilteredList
