import Gibbs.Readout.Average

/-! # Control the smoothing from real-time dynamics on a fixed interval -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open MeasureTheory

lemma tail (w : 0 ≤ v) (a : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t x : ℝ), x ≤ 20 → x ≤ δ * exp (v*|2*t|) →
      x ≤ ε * exp |t| := by
  let L := 20/ε
  refine ⟨ε / exp (v*(2*L)), by positivity,?_⟩
  intro t x b h
  rcases le_total L |t| with g|g
  · refine b.trans ((div_le_iff₀' a).mp (g.trans ?_))
    linarith [add_one_le_exp |t|]
  apply h.trans
  apply le_trans _ (le_mul_of_one_le_right a.le (one_le_exp (abs_nonneg t)))
  nth_rw 2 [←div_mul_cancel₀ ε (exp_pos (v*(2*L))).ne']
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by rw [abs_mul,abs_of_pos zero_lt_two];gcongr) w)) (by positivity)

def Close (v δ ε : ℝ) :=
  ∀ {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    (f : Op μ →⋆ₐ[ℂ] Op κ) (D : Energy μ) (K : Energy κ) (X : Op μ),
    ‖X‖ ≤ 10 → (∀ t, ‖f (D.rotate t X) - K.rotate t (f X)‖ ≤ δ * exp (v*|t|)) →
    ‖f (smooth D X) - smooth K (f X)‖ ≤ ε

theorem compare (w : 0 ≤ v) (a : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ Close v δ ε := by
  let M := ∫ t, Parent.envelopeT t
  have p : 0 ≤ M := integral_nonneg Parent.envelopeT_nonneg
  let b := ε/(2*M+1)
  obtain ⟨δ,o,g⟩ := tail w (show 0 < b by unfold b;positivity)
  refine ⟨δ,o,?_⟩
  intro μ κ _ _ _ _ f D K X u h
  rw [←(average D X).2,←(average K (f X)).2]
  apply (Parent.compare_integrals f (average D X).1 (average K (f X)).1
    Parent.envelopeT_int (C := 2*b) ?_).trans
  · rw [mul_comm 2,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by
      unfold b;positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  intro t
  rw [integrand,integrand,map_smul,←smul_sub,norm_smul,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_of_nonneg (Rows.density_pos t).le]
  have c := ((embed_norm f _).trans (D.rotate_norm (2*t) X)).trans u
  have e := (K.rotate_norm (2*t) (f X)).trans ((embed_norm _ _).trans u)
  have y := g t _ ((norm_sub_le _ _).trans ((add_le_add c e).trans (by norm_num))) (h _)
  apply (mul_le_mul_of_nonneg_left y (mul_nonneg zero_le_two (Rows.density_pos t).le)).trans
  rw [← mul_assoc, mul_right_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Parent.density_le _) (by unfold b;positivity)

end Gibbs.Readout
