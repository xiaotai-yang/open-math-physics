import Gibbs.Rows.Words

/-! # A linear bandwidth gives any prescribed exponential accuracy -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}
open Equilibrium
variable {η K L w p c : ℝ} {X : Region d} {U : Op (Bits Λ)}

def speed (r p : ℝ) := 2*(p+2+tailCost r)/r

lemma speed_pos (a : 0 < r) (h : 0 ≤ p) : 0 < speed r p := by
  have b := tailCost_nonneg r
  unfold speed
  positivity

lemma speed_eq (a : 0 < r) (p : ℝ) : r/2 * speed r p = p+2+tailCost r := by
  unfold speed
  field_simp

lemma error_bound (a : 0 < r) (h : 0 ≤ p) (k : 1 ≤ x) :
    tailCost r * tail r (speed r p * x) ≤ Copy.rate (p+2) x := by
  have d := speed_pos a h
  have z : 0 ≤ x := zero_le_one.trans k
  have b : tailCost r ≤ exp (tailCost r*x) := by
    linarith [le_mul_of_one_le_right (tailCost_nonneg r) k,add_one_le_exp (tailCost r*x)]
  apply (mul_le_mul_of_nonneg_right b (tail_nonneg _ _)).trans_eq
  rw [tail,abs_of_nonneg (mul_nonneg d.le z),←exp_add,Copy.rate,←mul_assoc (-(r/2)),
    neg_mul,speed_eq a]
  ring_nf

lemma word_error (p : ℝ) (n : ℕ) : 3^n * Copy.rate (p+2) n ≤ Copy.rate p n := by
  have b : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) b n)
    (Copy.rate_pos _ _).le).trans_eq
  rw [←exp_nat_mul,Copy.rate,←exp_add,Copy.rate]
  ring_nf

lemma filtered_slot (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (inc : Incident Λ V J) (j : 0 ≤ J) (b : 0 ≤ p) (z : 1 ≤ (n:ℝ))
    (x : Λ) (i : x.val ∈ S) (a : Fin 4) (Z : Op (Bits Λ)) :
    Approx H Z (Recovery.slot x a) (patch H S Z)
      (single (speed (width d R J) p * n)) (Copy.rate (p+2) n) := by
  have u := width_pos d R j
  have m := mul_nonneg (speed_pos u b).le (Nat.cast_nonneg (α := ℝ) n)
  rw [Recovery.slot]
  split
  · rename_i w
    let l : Λ × Axis := (x,⟨a.val,w⟩)
    have y := cut_tested m (onsite_norm Λ l) (seed_le i l.2 H Z)
    refine ⟨cut H (onsite Λ l) _,(cut_close u m (seed_decay h k inc j l)).trans
      (error_bound u b z),y,?_⟩
    rw [(cut_star H (onsite_hermitian Λ l) _).eq]
    exact y
  exact .one H Z _ (single_ge m) (Copy.rate_pos _ _).le

end Rows
end Gibbs
