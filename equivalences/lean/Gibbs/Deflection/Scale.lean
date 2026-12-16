import Gibbs.Deflection.Pressure

/-! # Absorb the energy term at the inverse length scale -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}
variable {Z U V : Op H.Space} {τ ω : State H.Space} {a b' x y : ℝ}

variable {M L w m T₀ : ℝ}

lemma absorption (s : 0 < m) (v : 12 * factor * T₀^2 * ε ≤ γ*w^2/2)
    (k : 12 * factor * T₀^2 * C ≤ m^2/2)
    (e : 0 ≤ x) (h : x ≤ 12 * factor * (T₀/m)^2 * (ε*m^2+C*x)) :
    x ≤ γ*w^2 := by
  have t : 12*factor*(T₀/m)^2*(ε*m^2+C*x) =
      12*factor*T₀^2*ε + (12*factor*T₀^2*C/m^2)*x := by field_simp
  have d : 12*factor*T₀^2*C/m^2 ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [k])
  linarith only [t,h,v,mul_le_mul_of_nonneg_right d e]

lemma choose (p : 0 < γ) (u : 0 < δ) (n : 0 < M) (l : 0 < L) :
    ∃ T₀ w ε : ℝ, 0 < T₀ ∧ 0 < w ∧ w ≤ 1 ∧ 0 < ε ∧ 6*w*M ≤ δ/2 ∧ L ≤ T₀*(δ/2) ∧
    12 * factor * T₀^2 * ε ≤ γ*w^2/2 := by
  have f := factor_nn
  let w := min 1 (δ/2/(6*M))
  let T₀ := L/(δ/2)
  have y : 0 < w := by unfold w;positivity
  refine ⟨T₀,w,(γ*w^2/2)/(12*factor*T₀^2+1),by unfold T₀;positivity,
    y,min_le_left _ _,by positivity,?_,(div_le_iff₀ (by positivity : 0 < δ/2)).mp le_rfl,?_⟩
  · rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < 6*M)).mp (min_le_right _ _)
  · refine (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)

lemma large (C T₀ : ℝ) :
    ∀ᶠ r : ℕ in atTop, 12*factor*T₀^2*C ≤ (r:ℝ)^2/2 := by
  obtain ⟨n,h⟩ := exists_nat_gt (2*(12*factor*T₀^2*C))
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with r j k
  have e := h.trans_le (Nat.cast_le.mpr j)
  have d : 1 ≤ (r:ℝ) := by exact_mod_cast k
  nlinarith only [e,d]

end Gibbs.Deflection
