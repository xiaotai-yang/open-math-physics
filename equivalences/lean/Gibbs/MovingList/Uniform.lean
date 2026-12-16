import Gibbs.MovingList.Moment

/-! # Uniform shifted-row locality for the entire enlarged list -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingList
open CKG Rows Parent Alignment Double Regularization Binning FilteredList
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {s t u v b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}
open Register FinitePatch Sandwich Direct

lemma rescale {Z : Op ((Layout.data d).V Λ)} (k : 0 ≤ C)
    (h : Tiny (Layout.data d) x p C ((exp (-|t|):ℂ) • Z)) :
    Tiny (Layout.data d) x p (C * exp (π * |t|)) Z := by
  have g := Moment.scale h (exp |t|:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,smul_smul,
    ←Complex.ofReal_mul,←exp_add,add_neg_cancel,exp_zero,Complex.ofReal_one,one_smul,
    mul_comm] at g
  exact Moment.mono g (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))) k)

lemma neutral (B : Bins r δ) (T : ℝ) (H : Sample d) (i : ↥H.sites × Index B) (s t : ℝ) :
    shiftedRow B T H i s t * (Purity.reference H).mat = 0 := by
  exact kills _ _

def Localized (F : Family d) (B : Bins r δ) (T : ℝ) (p : ℕ) (C : ℝ) : Prop :=
  ∀ {H : Sample d}, H ∈ F → ∀ (i : ↥H.sites × Index B) {s : ℝ}, |s| ≤ 1 → ∀ t,
    Tiny (Layout.data d) i.1.val p (C * exp (π * |t|)) (shiftedRow B T H i s t)

theorem uniform (h : Regular F) (B : Bins r δ) (e : 0 ≤ T) (p : ℕ) :
    ∃ C > 0, Localized F B T p C := by
  choose a v g using fun o => one h B e o p
  let C := ∑ o, a o
  have c : 0 < C := sum_pos (fun o _ => v o) univ_nonempty
  refine ⟨C,c,?_⟩
  rintro H i ⟨z,j,l,o⟩ s w t
  apply rescale c.le
  exact Moment.mono (g o i z j l w t) (single_le_sum (fun u _ => (v u).le) (mem_univ o))

end Gibbs.MovingList
