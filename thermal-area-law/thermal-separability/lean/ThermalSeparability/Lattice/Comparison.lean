import ThermalSeparability.Lattice.Input
import ThermalSeparability.Temperature

/-! Application of the time-zero comparison to all boxes. The
temperature-independent prefactor follows unconditionally for a small
end and for separations beyond a logarithmic multiple of b. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped ComplexOrder

theorem kms_two {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (ρ : State ((A × B) × G)) : kms ρ ≤ 2 := by
  let V := retain (ρ.eval sqrt)
  let W := retainSmall ((left ρ).eval sqrt)
  have h₁ : (gram V).trace = 1 := by
    have he : (gram V).trace.re = 1 := by rw [gram_trace,show V = _ from rfl,retain_hs,root_hs,one_pow]
    have hi := (Complex.nonneg_iff.mp (posSemidef_mul_conjTranspose_self V).trace_nonneg).2
    exact Complex.ext he hi.symm
  have h₂ : (gram W).trace = 1 := by
    have he : (gram W).trace.re = 1 := by rw [gram_trace,show W = _ from rfl,retainSmall_hs,root_hs,one_pow]
    have hi := (Complex.nonneg_iff.mp (posSemidef_mul_conjTranspose_self W).trace_nonneg).2
    exact Complex.ext he hi.symm
  have h := trace_diameter (State.ofMatrix (gram V) (posSemidef_mul_conjTranspose_self V) h₁)
    (State.ofMatrix (gram W) (posSemidef_mul_conjTranspose_self W) h₂)
  rw [State.ofMatrix_mat, State.ofMatrix_mat] at h
  exact h

theorem quarter_exp {x : ℝ} (hx : 0 ≤ x) (c r b : ℝ) :
    (x * exp (-c*r/b) * x) ^ (1/4 : ℝ) = √x * exp (-(c/4)*r/b) := by
  let v := √x * exp (-(c/4)*r/b)
  have hv : 0 ≤ v := by unfold v; positivity
  have he : v ^ 4 = x * exp (-c*r/b) * x := by
    unfold v
    rw [mul_pow,← exp_nat_mul]
    rw [show √x ^ 4 = x^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hx]]
    rw [show (↑(4:ℕ):ℝ) * (-(c/4)*r/b) = -c*r/b by push_cast; ring]
    ring
  rw [← he,show (1/4:ℝ) = (↑(4:ℕ):ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast hv (by decide : (4:ℕ) ≠ 0)

theorem universal_comparison (D d R : ℕ) (hr : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      kms (ends Λ H.σ dis) ≤ min 2 (K * √(size Λ A C b) * exp (-c*r/b)) := by
  obtain ⟨M,c,hm,hc,hi⟩ := lattice_inputs D d R hr
  have hz := zeroConstant_pos
  refine ⟨zeroConstant * √M,c/4,by positivity,by positivity,?_⟩
  intro b hb Λ H A C r dis gap
  obtain ⟨h₁,h₂⟩ := hi b hb Λ H A C r dis gap
  have hs := size_nonneg Λ A C b
  have hn := le_min (mi_positive _ H.E.faithful A) (mi_positive _ H.E.faithful C)
  refine le_min (kms_two _) ((ends_error _ H.E.faithful dis).trans ?_)
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg (cmi_pos _ H.E.faithful dis) hn)
      (mul_le_mul h₁ h₂ hn (by positivity)) (by norm_num : (0:ℝ) ≤ 1/4)) hz.le).trans
  rw [quarter_exp (by positivity), sqrt_mul hm.le]
  exact le_of_eq (by ring)

theorem absorption {a b y K c r : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hK : 0 ≤ K)
    (he : y ≤ a * √b) (hc : 0 < c)
    (hs : (2/c)*log (2+b) ≤ r/b) :
    K * √y * exp (-c*r/b) ≤ K * √a * exp (-(c/2)*r/b) := by
  have h₀ := zero_lt_one.trans_le hb
  have h₁ : √(√b) ≤ exp ((c/2)*r/b) := by
    have hs' := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ c/2)
    have hl : log (2+b) ≤ (c/2)*r/b := by
      rw [← mul_div_assoc] at hs'
      convert hs' using 1
      field_simp
    have hsqr {t : ℝ} (ht : 1 ≤ t) : √t ≤ t :=
      sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    have hh : √(√b) ≤ b := (hsqr (one_le_sqrt.mpr hb)).trans (hsqr hb)
    exact (hh.trans (show b ≤ 2+b by linarith)).trans
      ((exp_log (by positivity : 0 < 2+b)).symm.trans_le (exp_le_exp.mpr hl))
  have hm : √y ≤ √a * exp ((c/2)*r/b) :=
    (sqrt_le_sqrt he).trans (by rw [sqrt_mul ha]; gcongr)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK)
    (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, mul_assoc (K * √a), ← exp_add]
  congr 2
  ring

theorem direct_regimes (D d R : ℕ) (hr : 1 ≤ R) :
    ∃ K c L : ℝ, 0 < K ∧ 0 < c ∧ 0 < L ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      min A.card C.card ≤ (area Λ A C)^2 ∨ L * log (2+b) ≤ r/b →
      kms (ends Λ H.σ dis) ≤ min 2 (K * √(area Λ A C) * exp (-c*r/b)) := by
  obtain ⟨K,c,hK,hc,h⟩ := universal_comparison D d R hr
  refine ⟨max 2 K,c/2,2/c,by positivity,by positivity,by positivity,?_⟩
  intro b hb Λ H A C r dis gap hcase
  have h' := h b hb Λ H A C r dis gap
  have ha := Nat.cast_nonneg (α := ℝ) (area Λ A C)
  refine le_min (kms_two _) ?_
  rcases hcase with he|he
  · have hv : size Λ A C b ≤ (area Λ A C:ℝ)^2 := by
      apply (min_le_left _ _).trans
      exact_mod_cast he
    have hs := (sqrt_le_sqrt hv).trans_eq (sqrt_sq ha)
    apply h'.trans
    have hi := cap_power (K := K) ha (le_refl 1) b c r
    simp only [pow_one,Nat.cast_one,mul_one] at hi
    exact (min_le_min_left 2 (by gcongr)).trans hi
  · have hg := absorption ha hb hK.le (min_le_right (min (A.card:ℝ) C.card) _) hc he
    exact ((h'.trans (min_le_right _ _)).trans hg).trans (by gcongr; exact le_max_right _ _)

end ThermalSeparability
