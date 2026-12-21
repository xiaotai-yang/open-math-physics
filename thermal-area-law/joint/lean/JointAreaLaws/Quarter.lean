import JointAreaLaws.ComplexCuts
import JointAreaLaws.Dynamics

/-! The dynamical scale from the complex quarter power. Time s = t/β.
At high temperature we use the linear estimate. At low temperature the
integer layer width is the ceiling of the time scale itself. -/
noncomputable section
namespace JointAreaLaws
open Gibbs Real

theorem timeScale_one {b : ℝ} (hb : 0 ≤ b) (s : ℝ) : 1 ≤ timeScale b s :=
  (one_le_sqrt.mpr (le_add_of_nonneg_right hb)).trans (le_add_of_nonneg_right (by positivity))

theorem timeScale_quarter_sq {b : ℝ} (hb : 1 ≤ b) (s : ℝ) {z : ℂ}
    (hz : z.re = 1/4) (ht : |z.im| = |s|) :
    b * ‖z‖^2 ≤ 2*(timeScale b s)^2 := by
  have hp : 0 < b := by linarith
  have hu : 0 < √(1+b) := by positivity
  have he : (b*|s|/√(1+b))^2 = b^2 * s^2 / (1+b) := by
    rw [div_pow,mul_pow,sq_abs,sq_sqrt (by positivity)]
  have hw : b*s^2 ≤ 2*(b*|s|/√(1+b))^2 := by
    rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ b^2-b by nlinarith) (sq_nonneg s)]
  have hs : z.im ^ 2 = s^2 := by rw [← sq_abs,ht,sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,hz,← sq z.im,hs]
  have hn : 0 ≤ b*|s|/√(1+b) := by positivity
  have hi : 0 ≤ √(1+b) * (b*|s|/√(1+b)) := by positivity
  unfold timeScale
  rw [add_sq]
  nlinarith [sq_sqrt (by positivity : 0 ≤ 1+b)]

theorem timeScale_hot {b : ℝ} (hb : 0 < b) (h : b ≤ 1) (s : ℝ) {z : ℂ}
    (hz : z.re = 1/4) (ht : |z.im| = |s|) : b * ‖z‖ ≤ 3 * timeScale b s := by
  have h₂ : √(1+b) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h₁ := one_le_sqrt.mpr (le_add_of_nonneg_right hb.le)
  have hv : b*|s| ≤ 2*(b*|s|/√(1+b)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ b*|s|)).trans_eq (mul_comm _ _)
  have he := Complex.norm_le_abs_re_add_abs_im z
  rw [hz,ht,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at he
  unfold timeScale
  nlinarith [mul_le_mul_of_nonneg_left he hb.le, show 0 ≤ b*|s|/√(1+b) by positivity]

namespace Box
variable {D d R u a : ℕ} {Λ : Box D d} {b : ℝ} {z : ℂ}

def quarterRate (D d R : ℕ) :=
  3 * linearCost D d R + (8 * geometryCost D R * log (max d 1:ℕ) + 24 +
    33 * siteCost D d R * geometryCost D R)

theorem quarterRate_pos (D d R : ℕ) : 0 < quarterRate D d R := by
  have h := linearCost_nonneg D d R
  have h' := log_nonneg (show (1:ℝ) ≤ (max d 1:ℕ) by exact_mod_cast le_max_right d 1)
  unfold quarterRate geometryCost siteCost
  positivity

theorem budget_bound (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : ℝ)
    (hz : z.re = 1/4) (ht : |z.im| = |s|) (hu : u = ⌈timeScale b s⌉₊) :
    complexBudget D d R a u b z ≤ quarterRate D d R * a * timeScale b s := by
  let y := timeScale b s
  let g := geometryCost D R
  let c := siteCost D d R
  have hc : 0 ≤ c := by unfold c siteCost; positivity
  have hg : 0 ≤ g := by unfold g geometryCost; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl := log_nonneg hd'
  have hp : 0 < b := by linarith
  have hy : 1 ≤ y := timeScale_one hp.le s
  have hy' : 0 < y := by linarith
  have hlow : y ≤ u := hu.symm ▸ Nat.le_ceil y
  have hhigh : (u:ℝ) ≤ 2*y := by
    rw [hu]
    change (⌈y⌉₊:ℝ) ≤ 2*y
    linarith [Nat.ceil_lt_add_one hy'.le]
  have up := hy'.trans_le hlow
  have h₁ : b/u ≤ y := by
    rw [div_le_iff₀ up]
    have h : √(1+b) ≤ y := le_add_of_nonneg_right (by positivity)
    have hh := mul_le_mul h (h.trans hlow) (sqrt_nonneg _) hy'.le
    rw [mul_self_sqrt (by positivity)] at hh
    linarith
  have h₂ : b*‖z‖^2/u ≤ 2*y := by
    rw [div_le_iff₀ up]
    nlinarith [show b*‖z‖^2 ≤ 2*y^2 from timeScale_quarter_sq hb s hz ht]
  have h₃ : 3/2*log 16 ≤ 24*a*y := by
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),one_le_mul_of_one_le_of_one_le ha' hy]
  have he : complexBudget D d R a u b z =
      13/4*g*log d*a*u + 3/2*log 16 + c*g*a*(b/u + 16*(b*‖z‖^2/u)) := by
    unfold complexBudget
    dsimp only
    rw [hz]
    unfold c g
    field_simp; ring
  rw [he]
  calc
    _ ≤ 13/4*g*log d*a*(2*y) + 24*a*y + c*g*a*(y + 16*(2*y)) := by gcongr
    _ ≤ _ := by
      rw [quarterRate,max_eq_left hd]
      change _ ≤ (3*linearCost D d R + (8*g*log d + 24 + 33*c*g))*a*y
      linarith [show 0 ≤ g*log d*a*y by positivity,
        show 0 ≤ linearCost D d R*a*y from mul_nonneg
          (mul_nonneg (linearCost_nonneg _ _ _) (Nat.cast_nonneg _)) hy'.le]

theorem Local.complex_quarter (H : Λ.Local R b) (A : Λ.Region) (hr : 1 ≤ R)
    (hb : 0 < b) (s : ℝ) (hz : z.re = 1/4) (ht : |z.im| = |s|)
    (δ : ℝ) (hδ : 0 < δ) :
    Cheap 4 (Λ.across A (cp H.σ z))
      (exp (quarterRate D d R * Λ.boundary A * timeScale b s)+δ) := by
  have hp : 0 < z.re := by linarith
  have hq : z.re < 1 := by linarith
  have he : 1/z.re = 4 := by rw [hz];norm_num
  have hl := H.linear_complex A hb hp hq.le δ hδ
  rw [he] at hl
  by_cases ha : Λ.boundary A = 0
  · simpa [ha] using hl
  rcases le_total b 1 with h|h
  · refine hl.mono (add_le_add (exp_le_exp.mpr ?_) le_rfl)
    have hle : 3 * linearCost D d R ≤ quarterRate D d R := by
      have hlog := log_nonneg (show (1:ℝ) ≤ (max d 1:ℕ) by exact_mod_cast le_max_right d _)
      unfold quarterRate geometryCost siteCost
      exact le_add_of_nonneg_right (by positivity)
    have h1 := linearCost_nonneg D d R
    have h2 := timeScale_nonneg hb.le s
    calc
      _ ≤ linearCost D d R * Λ.boundary A * (3*timeScale b s) :=
        mul_le_mul_of_nonneg_left (timeScale_hot hb h s hz ht) (by positivity)
      _ = 3*linearCost D d R*Λ.boundary A*timeScale b s := by ring
      _ ≤ _ := by gcongr
  · have hu : 0 < ⌈timeScale b s⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le (timeScale_one hb.le s))
    have hk := H.complex_at_width A hr hb hu hp hq
    rw [he] at hk
    exact hk.mono ((exp_le_exp.mpr (budget_bound Λ.size_pos (Nat.one_le_iff_ne_zero.mpr ha)
      h s hz ht rfl)).trans (le_add_of_nonneg_right hδ.le))

end Box
end JointAreaLaws
