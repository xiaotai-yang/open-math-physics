import Gibbs.MovingList.Row

/-! # Uniform spatial moments at every time, for each cell -/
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

lemma seed_size (B : Bins r δ) (j : |s| ≤ 1) (e : 0 ≤ T) (o : Option ↥B.points)
    (l : Bool) (t : ℝ) (H : Sample d) (x : H.sites) (a : Axis) :
    ‖atSeed (scaled B T o l s t) H x a‖ ≤ 2 * amount B T o := by
  rw [atSeed,scaled,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (row_size B H.energy (onsite_norm _ _).le j e o l t)
    (exp_pos _).le).trans_eq (cancel _ _)

theorem one (h : Regular F) (B : Bins r δ) (e : 0 ≤ T) (o : Option ↥B.points) (p : ℕ) :
    ∃ a > 0, ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (j : Axis) (l : Bool)
      {s : ℝ}, |s| ≤ 1 → ∀ t, Tiny (Layout.data d) x.val p a (atSeed (scaled B T o l s t) H x j) := by
  obtain ⟨R,J,u⟩ := h
  obtain ⟨K,k,m⟩ := movement d R u.nonneg
  have v := mul_nonneg zero_le_two (amount_nonneg B e o)
  obtain ⟨a,n,g⟩ := Moment.bounded d p (2*R) (mul_nonneg v k.le) (radiusRate_pos d R J) v
  refine ⟨a,n,?_⟩
  intro H i x j l s w t
  exact g (FinitePatch.locate m k u i (stable B w e o l t _) x j)
    (seed_size B w e o l t H x j)

def shiftedRow (B : Bins r δ) (T : ℝ) (H : Sample d) (i : ↥H.sites × Index B) (s t : ℝ) :=
    residualMap H.energy (move H.energy (list B T H i) s t)

end Gibbs.MovingList
