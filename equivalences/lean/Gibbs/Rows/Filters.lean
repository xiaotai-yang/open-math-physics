import Gibbs.Rows.Budget

/-! # The exact patch energy supplies all the hypotheses on the filtered tests -/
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

def exponent (d R : ℕ) (J p : ℝ) := costRate (speed (width d R J) p)

lemma exponent_pos (d R : ℕ) (j : 0 ≤ J) (b : 0 ≤ p) :
    0 < exponent d R J p :=
  costRate_pos (speed_pos (width_pos d R j) b).le

theorem filters (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (inc : Incident Λ V J) (j : 0 ≤ J) (b : 0 ≤ p) (z : 1 ≤ (n:ℝ))
    (s : S.card ≤ n) (Z : Op (Bits Λ)) :
    Filters H Z S (Copy.budget (exponent d R J p) n)
      (sqrt (patch H S Z) * Copy.budget (exponent d R J p) n) (Copy.rate p n) := by
  let t := speed (width d R J) p
  have u : 0 ≤ t := (speed_pos (width_pos d R j) b).le
  have a := single_ge (mul_nonneg u (Nat.cast_nonneg (α := ℝ) n))
  have e := (Copy.rate_pos (p+2) n).le
  have m := Copy.rate_one (b := p+2) (by positivity) (Nat.cast_nonneg (α := ℝ) n)
  intro P v
  obtain ⟨A,l,g,f⟩ := word a e m
    (fun x i a => filtered_slot h k inc j b z x i a Z) (Subset.refl S) v
  have w : 2*(2*single (t*n))^S.card ≤ Copy.budget (costRate t) n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) s) zero_le_two).trans
      (word_cost u z)
  exact ⟨A,l.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) s) e).trans (word_error p n)),
    g.enlarge w,f.enlarge w⟩

end Rows
end Gibbs
