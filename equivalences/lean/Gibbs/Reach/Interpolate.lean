import Gibbs.FinitePatch.Choice

/-! # Trade half the spatial moments for a frequency envelope -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma transfer {A : Op (G.V Λ)} (h : Tiny G x (p+p) a A) (k : 0 ≤ b)
    (g : ‖A‖ ≤ a*b^2) : Tiny G x p (a*b) A := by
  have e := Moment.nonneg h
  constructor
  · rcases le_total b 1 with l|l
    · exact g.trans (mul_le_mul_of_nonneg_left (by nlinarith) e)
    exact h.1.trans (le_mul_of_one_le_right e l)
  intro m i
  have z : 0 < (m:ℝ)^p := by positivity
  rcases le_total (b*(m:ℝ)^p) 1 with l|l
  · refine ⟨0,⟨0,map_zero _⟩,?_⟩
    rw [zero_sub,norm_neg]
    refine (mul_le_mul_of_nonneg_right g z.le).trans ?_
    rw [show a*b^2*(m:ℝ)^p = a*b*(b*(m:ℝ)^p) by ring]
    exact mul_le_of_le_one_right (by positivity) l
  obtain ⟨B,o,j⟩ := h.2 m i
  refine ⟨B,o,(mul_le_mul_iff_left₀ z).mp ?_⟩
  rw [mul_assoc,mul_assoc a,←pow_add]
  exact j.trans (le_mul_of_one_le_right e l)

def envelope (r u : ℝ) := Rows.tail (r/2) u + Rows.tail (r/2) (u+1)

lemma pos (r u : ℝ) : 0 < envelope r u := by unfold envelope Rows.tail; positivity

lemma finite (h : 0 < r) : Integrable (envelope r) :=
  (tail_finite (half_pos h)).add ((tail_finite (half_pos h)).comp_add_right 1)

lemma at_most (h : 0 < r) (u : ℝ) : envelope r u ≤ 2 := by
  have l (v : ℝ) : Rows.tail (r/2) v ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  exact (add_le_add (l u) (l (u+1))).trans_eq (by ring)

lemma square_bound (r u : ℝ) : envelopeR r u ≤ front r * envelope r u^2 := by
  have m (s : ℝ) : Rows.tail r s = Rows.tail (r/2) s ^2 := by
    rw [Rows.tail, Rows.tail, sq, ←exp_add]
    congr 1
    ring
  apply mul_le_mul_of_nonneg_left _ (front_pos _).le
  rw [m u,m (u+1),envelope]
  nlinarith [mul_nonneg (tail_nonneg (r/2) u) (tail_nonneg (r/2) (u+1))]


end Gibbs.Reach
