import Gibbs.Open3.Chart

/-! # Two-sided size estimates for the common complex path coefficient -/
noncomputable section
open Real Metric
open scoped Topology
namespace Gibbs.Open3
variable {d n : ℕ} {t m K a b ρ D : ℝ} {z w : ℂ}

def slope (t : ℝ) := (t/(1+t) + t/(1-t))/2

def pathChange (t m : ℝ) (z : ℂ) := -(strength t (z/m) - strength t 0)

lemma slope_pos (i : 0 < t) (j : t < 1) : 0 < slope t := by
  have := sub_pos.mpr j
  unfold slope
  positivity

lemma slope_eq (i : 0 < t) (j : t < 1) :
    HasDerivAt (strength t) (slope t : ℂ) 0 := by
  have h := (Complex.hasDerivAt_exp 0).const_mul (t:ℂ)
  have p : 1 + (t:ℂ)*Complex.exp 0 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.exp_zero,mul_one,Complex.add_re,Complex.one_re,Complex.ofReal_re]
    linarith
  have q : 1 - (t:ℂ)*Complex.exp 0 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.exp_zero,mul_one,Complex.sub_re,Complex.one_re,Complex.ofReal_re]
    linarith
  have v := (((h.const_add 1).clog p).sub ((h.const_sub 1).clog q)).div_const 2
  simpa only [slope,strength,Complex.exp_zero,mul_one,neg_div,sub_neg_eq_add,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_ofNat] using v

lemma first_order (i : 0 < t) (j : t < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w‖ < r →
      ‖strength t w - strength t 0 - w*slope t‖ ≤ slope t/10 * ‖w‖ := by
  have k := slope_pos i j
  obtain ⟨r,p,l⟩ := Metric.eventually_nhds_iff.mp
    ((slope_eq i j).isLittleO.bound (by positivity : 0 < slope t/10))
  refine ⟨r,p,fun w h => ?_⟩
  simpa only [sub_zero,smul_eq_mul] using l (by simpa using h : dist w 0 < r)

lemma modulus (h : 0 < m) (k : 0 < D) (l : ‖z‖ ≤ 5) (u : 1 < |z.im|)
    (e : ‖w - z/m*D‖ ≤ D/10 * ‖z/m‖) :
    D/2/m ≤ |w.im| ∧ ‖w‖ ≤ 6*D/m := by
  have j : ‖z/m‖ ≤ 5/m := by
    rw [norm_div,Complex.norm_of_nonneg h.le]
    exact div_le_div_of_nonneg_right l h.le
  have f : ‖w - z/m*D‖ ≤ D/10 * (5/m) :=
    e.trans (mul_le_mul_of_nonneg_left j (by positivity))
  constructor
  · have g := (Complex.abs_im_le_norm _).trans f
    rw [Complex.sub_im,Complex.im_mul_ofReal,Complex.div_ofReal_im] at g
    have a : 1/m*D ≤ |z.im/m*D| := by
      rw [abs_mul,abs_div,abs_of_pos h,abs_of_pos k]
      gcongr
    have c := abs_sub_abs_le_abs_sub (z.im/m*D) w.im
    rw [abs_sub_comm] at c
    have y : 1/m*D - D/10 * (5/m) = D/2/m := by ring
    linarith
  apply (norm_le_norm_sub_add w (z/m*D)).trans
  rw [norm_mul,Complex.norm_of_nonneg k.le]
  exact (add_le_add f (mul_le_mul_of_nonneg_right j k.le)).trans (by
    field_simp
    linarith)

theorem coefficient_bounds (i : 0 < t) (j : t < 1) :
    ∃ N : ℝ, 0 < N ∧ ∀ m : ℝ, N ≤ m → ∀ z : ℂ, ‖z‖ ≤ 5 → 1 < |z.im| →
      slope t/2/m ≤ |(pathChange t m z).im| ∧ ‖pathChange t m z‖ ≤ 6*slope t/m := by
  obtain ⟨r,p,v⟩ := first_order i j
  have f : 0 < 5/r := by positivity
  refine ⟨5/r+1,by positivity,fun m k z l u => ?_⟩
  have h : 0 < m := by linarith
  have e : ‖z/m‖ < r := by
    rw [norm_div,Complex.norm_of_nonneg h.le,div_lt_iff₀ h]
    linarith [(div_lt_iff₀ p).mp (show 5/r < m by linarith)]
  simpa only [pathChange,Complex.neg_im,abs_neg,norm_neg] using
    modulus h (slope_pos i j) l u (v _ e)

end Gibbs.Open3
