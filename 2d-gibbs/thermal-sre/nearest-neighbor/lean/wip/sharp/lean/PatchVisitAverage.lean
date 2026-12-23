import GibbsDepth.CircuitVisits
import GibbsDepth.GradedTransport

/-!
# The exact average of one visit

draft
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace VisitAverage
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport

/-! ### Columns with characters of the old seed -/

section Columns
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (I : Finset V) {S Y : Type*}
  [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

/-- **A new column with a character of the old seed.** The old vectors `v` have the messages `(l, y)` with a
seed `l`. The column of the message `y` collects them with the amplitudes `A l y`, the character `k` of the
seed and the norm `q ^ (-|S| / 2)`. -/
def charCol (v : Word (S ⊕ Y) q → Word I q → ℂ) (A : Word S q → Word Y q → ℂ) (k : Word S q)
    (y : Word Y q) : Word I q → ℂ :=
  ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • ∑ l, (seedPhase k l * A l y) • v (Sum.elim l y)

omit [Fintype V] in
/-- **The average over the characters** removes the cross terms between different old seeds. -/
theorem sum_charCol (v : Word (S ⊕ Y) q → Word I q → ℂ) (A : Word S q → Word Y q → ℂ) (y : Word Y q) :
    ∑ k, vecMulVec (charCol I v A k y) (star (charCol I v A k y)) =
      ∑ l, ((‖A l y‖ ^ 2 : ℝ) : ℂ) • vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) := by
  have hN : ((q ^ Fintype.card S : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q))
  have hc : ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ * star ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    exact HidingCode.inv_sqrt_mul_self _
  ext i j
  have h1 (k : Word S q) : charCol I v A k y i * star (charCol I v A k y j) =
      ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ * ∑ l, ∑ l', (seedPhase k l * star (seedPhase k l')) *
        ((A l y * v (Sum.elim l y) i) * star (A l' y * v (Sum.elim l' y) j)) := by
    rw [← hc]
    simp only [charCol, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, star_mul', star_sum]
    rw [mul_mul_mul_comm, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => sum_congr rfl fun l' _ => by ring
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, h1]
  rw [← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, sum_eq_single l (fun l' _ hl => by rw [← sum_mul, sum_seedPhase, if_neg hl.symm, zero_mul])
    (by simp), ← sum_mul, sum_seedPhase, if_pos rfl, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have h2 : ((‖A l y‖ ^ 2 : ℝ) : ℂ) = A l y * star (A l y) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [h2, star_mul']
  ring

end Columns

end VisitAverage
end GibbsDepth
