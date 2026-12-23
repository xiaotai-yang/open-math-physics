import GibbsDepth.ExactCodes
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic frames near a pure letter

An exact code (`ExactCodes.Code.hides`) needs at every site a *frame* of the prescribed density `ρ`: unit
vectors `f u`, one for every word `u` of a few uniform letters, whose projectors have the average `ρ`. An
eigenbasis of `ρ` gives such vectors, but it is not an analytic function of `ρ`. For the change of scale with
circuits the codes have to be power series in the noise and in the spread of the labels. This file gives
explicit frames for all densities

  `ρ = |w⟩⟨w| + η² R`,   `R` close to `R0 w = 1 / q - |w⟩⟨w|`,

which are holomorphic functions of the amplitude `η` of the noise and of the matrix `R`.

**The construction.** Every vector is `α |w⟩ + β χ` with `α² + β² ‖χ‖² = 1` and a fixed direction `χ`
orthogonal to `|w⟩`. There are two kinds of events.
* `(a, k)`, with the direction `i^k |a⟩`. The numbers `al z` and `be z` satisfy `al z * be z = z / 2`, so
  these events give the matrix elements of `ρ` between `w` and `a`, one real part for every `k`.
* `(a, b, k)`, with the direction `|a⟩ + i^k |b⟩`. The phase of `β` is averaged by one more letter. The
  projectors on these directions span all matrices off `w`, and the coefficients `η² lam` are positive because
  they are close to `η² q³ / 8`. All components `β` are roots of positive numbers close to a fixed one, so
  they are analytic. The events are numbered by words of five letters, and all other words give the vector
  `|w⟩`.

**Results.** The region of the parameters is `Near w η R`.
* `isFrame_letterFrame`: for real `η` and Hermitian traceless `R` in the region, `letterFrame w η R` is a
  frame.
* `letterFrame w η R u = |w⟩ + η • letterPart w η R u`, with `vnorm_letterFrame_le`, `vnorm_letterPart_le` for
  all complex parameters in the region, and `differentiableAt_letterPart`.
* `exists_letterPart_series`: along a holomorphic curve of parameters on a disc of radius `T`, the vector
  `letterPart` is a power series with coefficients at most `2 q³ / T ^ n`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace LetterFrames
open ExactCodes Complex

/-! ### The root near one -/

/-- The square root of `1 + z`. -/
def cs (z : ℂ) : ℂ := (1 + z) ^ (2⁻¹ : ℂ)

theorem cs_sq (z : ℂ) : cs z ^ 2 = 1 + z := Complex.cpow_ofNat_inv_pow _ 2

theorem cs_zero : cs 0 = 1 := by simp [cs]

theorem one_add_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ∈ Complex.slitPlane := by
  left
  have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem cs_conj {z : ℂ} (hz : ‖z‖ < 1) : (starRingEnd ℂ) (cs z) = cs ((starRingEnd ℂ) z) := by
  have h := Complex.conj_cpow (1 + z) 2⁻¹ (Complex.mem_slitPlane_iff_arg.mp (one_add_mem_slitPlane hz)).1
  rw [cs, cs]
  simp only [map_add, map_one, map_inv₀, Complex.conj_ofNat] at h
  exact h.symm

theorem differentiableAt_cs {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ cs z :=
  ((differentiableAt_const 1).add differentiableAt_id).cpow_const (one_add_mem_slitPlane hz)

theorem re_cs_nonneg (z : ℂ) : 0 ≤ (cs z).re := by
  rw [cs, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem norm_cs_sub_one_le (z : ℂ) : ‖cs z - 1‖ ≤ ‖z‖ := by
  have h1 : (cs z - 1) * (cs z + 1) = z := by linear_combination cs_sq z
  have h2 : 1 ≤ ‖cs z + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith [re_cs_nonneg z]
  calc ‖cs z - 1‖ ≤ ‖cs z - 1‖ * ‖cs z + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h2
    _ = ‖z‖ := by rw [← norm_mul, h1]

theorem norm_cs_sq (z : ℂ) : ‖cs z‖ ^ 2 = ‖1 + z‖ := by rw [← norm_pow, cs_sq]

theorem norm_cs_sq_le (z : ℂ) : ‖cs z‖ ^ 2 ≤ 1 + ‖z‖ := by
  rw [norm_cs_sq]
  exact (norm_add_le _ _).trans (by rw [norm_one])

theorem le_norm_cs_sq (z : ℂ) : 1 - ‖z‖ ≤ ‖cs z‖ ^ 2 := by
  rw [norm_cs_sq]
  have h := norm_sub_norm_le (1 : ℂ) (-z)
  rwa [norm_one, norm_neg, sub_neg_eq_add] at h

theorem cs_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : cs z ≠ 0 := fun h => by
  have h1 := le_norm_cs_sq z
  rw [h, norm_zero] at h1
  norm_num at h1
  linarith

/-! ### Two numbers with a given product -/

/-- `al z ^ 2 + be z ^ 2 = 1` and `al z * be z = z / 2`. -/
def al (z : ℂ) : ℂ := cs ((cs (-z ^ 2) - 1) / 2)

/-- The partner of `al`. -/
def be (z : ℂ) : ℂ := z / 2 / al z

section AlBe
variable {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)

theorem norm_half_le (z : ℂ) : ‖(cs (-z ^ 2) - 1) / 2‖ ≤ ‖z‖ ^ 2 / 2 := by
  have h := norm_cs_sub_one_le (-z ^ 2)
  rw [norm_neg, norm_pow] at h
  rw [norm_div, Complex.norm_ofNat]
  linarith

theorem al_zero : al 0 = 1 := by simp [al, cs_zero]

theorem be_zero : be 0 = 0 := by simp [be]

include hz

theorem norm_neg_sq_lt : ‖-z ^ 2‖ < 1 := by
  rw [norm_neg, norm_pow]
  nlinarith [norm_nonneg z]

theorem norm_half_le' : ‖(cs (-z ^ 2) - 1) / 2‖ ≤ 1 / 2 := by
  have := norm_half_le z
  nlinarith [norm_nonneg z]

theorem al_ne_zero : al z ≠ 0 := cs_ne_zero ((norm_half_le' hz).trans_lt (by norm_num))

theorem be_mul_al : be z * al z = z / 2 := div_mul_cancel₀ _ (al_ne_zero hz)

theorem al_sq_add_be_sq : al z ^ 2 + be z ^ 2 = 1 := by
  have h1 : al z ^ 2 = (1 + cs (-z ^ 2)) / 2 := by rw [al, cs_sq]; ring
  have h2 := cs_sq (-z ^ 2)
  have h3 : 1 + cs (-z ^ 2) ≠ 0 := fun h => al_ne_zero hz (by
    have : al z ^ 2 = 0 := by rw [h1, h, zero_div]
    exact (pow_eq_zero_iff two_ne_zero).mp this)
  rw [be, div_pow, h1]
  field_simp
  linear_combination h2

theorem al_conj : (starRingEnd ℂ) (al z) = al ((starRingEnd ℂ) z) := by
  rw [al, cs_conj ((norm_half_le' hz).trans_lt (by norm_num)), map_div₀, map_sub, cs_conj (norm_neg_sq_lt hz),
      al,
    map_ofNat, map_neg, map_pow, map_one]

theorem be_conj : (starRingEnd ℂ) (be z) = be ((starRingEnd ℂ) z) := by
  rw [be, be, map_div₀, map_div₀, al_conj hz, map_ofNat]

theorem half_le_norm_al_sq : 1 / 2 ≤ ‖al z‖ ^ 2 := by
  have h1 := le_norm_cs_sq ((cs (-z ^ 2) - 1) / 2)
  have h2 := norm_half_le' hz
  rw [al]
  linarith

theorem norm_al_sq_le : ‖al z‖ ^ 2 ≤ 3 / 2 := by
  have h1 := norm_cs_sq_le ((cs (-z ^ 2) - 1) / 2)
  have h2 := norm_half_le' hz
  rw [al]
  linarith

theorem norm_be_le : ‖be z‖ ≤ ‖z‖ := by
  have h1 := half_le_norm_al_sq hz
  have h2 : 1 / 2 ≤ ‖al z‖ := by nlinarith [norm_nonneg (al z)]
  rw [be, norm_div, norm_div, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

theorem differentiableAt_al : DifferentiableAt ℂ al z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => cs (-z ^ 2)) z :=
    DifferentiableAt.comp (g := cs) (f := fun z : ℂ => -z ^ 2) z (differentiableAt_cs (norm_neg_sq_lt hz))
      (by fun_prop)
  exact DifferentiableAt.comp (g := cs) (f := fun z : ℂ => (cs (-z ^ 2) - 1) / 2) z
    (differentiableAt_cs ((norm_half_le' hz).trans_lt (by norm_num))) ((h1.sub_const 1).div_const 2)

end AlBe

/-! ### Fourth roots of one -/

/-- The fourth roots of one. -/
def sg (k : Fin 4) : ℂ := I ^ (k : ℕ)

theorem star_sg_mul_self (k : Fin 4) : star (sg k) * sg k = 1 := by
  rw [sg, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, map_pow, Complex.normSq_I, one_pow,
      Complex.ofReal_one]

theorem norm_sg (k : Fin 4) : ‖sg k‖ = 1 := by rw [sg, norm_pow, Complex.norm_I, one_pow]

theorem norm_star_sg (k : Fin 4) : ‖star (sg k)‖ = 1 := by rw [norm_star, norm_sg]

theorem sg_values : sg 0 = 1 ∧ sg 1 = I ∧ sg 2 = -1 ∧ sg 3 = -I := by
  refine ⟨by simp [sg], by simp [sg], ?_, ?_⟩
  · change I ^ 2 = -1
    exact I_sq
  · change I ^ 3 = -I
    exact I_pow_three

theorem star_sg_values : star (sg 0) = 1 ∧ star (sg 1) = -I ∧ star (sg 2) = -1 ∧ star (sg 3) = I := by
  obtain ⟨h0, h1, h2, h3⟩ := sg_values
  rw [h0, h1, h2, h3]
  simp

/-! ### The events and the vectors -/

section Frame
variable {q : ℕ}

/-- The events: `(a, k)` for the matrix elements between `w` and `a`, and `(a, b, k)` for the block off `w`.
-/
abbrev Ev (q : ℕ) := (Fin q × Fin 4) ⊕ (Fin q × Fin q × Fin 4)

/-- The basis vector of `a`, without the component along `w`. -/
def pv (w a : Fin q) : Fin q → ℂ := if a = w then 0 else Pi.single a 1

/-- The direction of an event. It is orthogonal to the vector of `w`. -/
def dir (w : Fin q) : Ev q → Fin q → ℂ
  | .inl (a, k) => sg k • pv w a
  | .inr (a, b, k) => pv w a + sg k • pv w b

/-- The phases of the events in the block off `w` are averaged. -/
def ph : Ev q → Fin q → ℂ
  | .inl _, _ => 1
  | .inr _, c => clockRoot q ^ (c : ℕ)

/-- The squared length of the direction. -/
def nu (w : Fin q) (e : Ev q) : ℝ := ∑ i, ‖dir w e i‖ ^ 2

variable (w : Fin q) (η : ℂ) (R : Matrix (Fin q) (Fin q) ℂ)

/-- The real and imaginary parts of the matrix elements between `w` and `a`. -/
def cross (a : Fin q) (k : Fin 4) : ℂ :=
  if a = w then 0 else (q : ℂ) ^ 5 * (star (sg k) * R a w + sg k * R w a) / 2

/-- The coefficient of the direction in an event of the first kind, up to the factor `η ^ 2`. -/
def bb (a : Fin q) (k : Fin 4) : ℂ := cross w R a k / 2 / al (η ^ 2 * cross w R a k)

/-- The contribution of the events of the first kind to the diagonal elements. -/
def sS (a : Fin q) : ℂ := η ^ 2 * ∑ k, bb w η R a k ^ 2

/-- What the events of the second kind have to produce, minus a multiple of the identity. -/
def xX (a b : Fin q) : ℂ :=
  if a = w ∨ b = w then 0 else (q : ℂ) ^ 5 * R a b - if a = b then sS w η R a + (q : ℂ) ^ 4 else 0

/-- The weights of the events of the second kind, up to the factor `η ^ 2`. -/
def lam (a b : Fin q) (k : Fin 4) : ℂ :=
  (q : ℂ) ^ 3 / 8 + (sg k * xX w η R a b + star (sg k) * xX w η R b a) / 8

/-- The coefficient of the vector of `w`. -/
def coA : Ev q → ℂ
  | .inl (a, k) => al (η ^ 2 * cross w R a k)
  | .inr (a, b, k) => cs (-(η ^ 2 * lam w η R a b k * nu w (.inr (a, b, k))))

/-- The coefficient of the direction, up to a factor `η`. -/
def coB : Ev q → ℂ
  | .inl (a, k) => η * bb w η R a k
  | .inr (a, b, k) => ((√((q : ℝ) ^ 3 / 8) : ℝ) : ℂ) * cs (lam w η R a b k / ((q : ℂ) ^ 3 / 8) - 1)

/-- The unit vector of an event and a letter `c`. -/
def evVec (c : Fin q) (e : Ev q) : Fin q → ℂ :=
  coA w η R e • Pi.single w 1 + (ph e c * (η * coB w η R e)) • dir w e

/-- `(coA - 1) / η`. -/
def coG : Ev q → ℂ
  | .inl (a, k) => -(η ^ 3 * bb w η R a k ^ 2) / (al (η ^ 2 * cross w R a k) + 1)
  | .inr (a, b, k) => -(η * lam w η R a b k * nu w (.inr (a, b, k))) /
      (cs (-(η ^ 2 * lam w η R a b k * nu w (.inr (a, b, k)))) + 1)

/-- The unit vector of an event is the letter `w` plus `η` times this vector. -/
def evPart (c : Fin q) (e : Ev q) : Fin q → ℂ :=
  coG w η R e • Pi.single w 1 + (ph e c * coB w η R e) • dir w e

/-- The deviation from the letter `w` for the noise of size one. -/
def R0 : Matrix (Fin q) (Fin q) ℂ := (q : ℂ)⁻¹ • 1 - Matrix.single w w 1

theorem pv_apply_self (a : Fin q) : pv w a w = 0 := by
  rw [pv]
  split_ifs with h
  · rfl
  · rw [Pi.single_apply, if_neg (Ne.symm h)]

theorem pv_apply_of_ne {i : Fin q} (hi : i ≠ w) (a : Fin q) : pv w a i = if a = i then 1 else 0 := by
  rw [pv]
  by_cases h : a = w
  · rw [if_pos h, if_neg fun h' => hi (h'.symm.trans h)]; rfl
  · rw [if_neg h, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

theorem dir_apply_self (e : Ev q) : dir w e w = 0 := by
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩ <;> simp [dir, pv_apply_self]

/-- The Fourier sums over the fourth roots of one that occur for the events of the second kind. -/
theorem sum_four (κ X X' x x' y y' : ℂ) :
    ∑ k : Fin 4, (κ + (sg k * X + star (sg k) * X') / 8) * ((x + sg k * x') * (y + star (sg k) * y')) =
      4 * κ * (x * y + x' * y') + (X * (x * y') + X' * (x' * y)) / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := sg_values
  obtain ⟨h0', h1', h2', h3'⟩ := star_sg_values
  rw [Fin.sum_univ_four, h0', h1', h2', h3', h0, h1, h2, h3]
  linear_combination (-2 * κ * x' * y' + (X - X') / 4 * (x' * y - x * y')) * I_sq

/-! ### The region -/

/-- The parameters for which the frame is defined: the noise `η ^ 2` is small, and `R` is close to the
deviation for the noise of size one. -/
structure Near : Prop where
  eta : 2 * (q : ℝ) ^ 3 * ‖η‖ ^ 2 ≤ 1
  mat : 8 * (q : ℝ) ^ 2 * ‖R - R0 w‖ ≤ 1

section Bounds
variable {w η R} (hq : 2 ≤ q) (h : Near w η R)

theorem R0_apply (i j : Fin q) : R0 w i j = (if i = j then (q : ℂ)⁻¹ else 0) - if i = w ∧
    j = w then 1 else 0 := by
  rw [R0, Matrix.sub_apply, Matrix.smul_apply, one_apply, single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  congr 1
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

include hq h

theorem norm_entry_le (i j : Fin q) : 8 * (q : ℝ) ^ 2 * ‖R i j - R0 w i j‖ ≤ 1 := by
  have h1 := ProductLaws.norm_entry_le (R - R0 w) i j
  rw [Matrix.sub_apply] at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h.mat

theorem norm_cross_le (a : Fin q) (k : Fin 4) : ‖cross w R a k‖ ≤ (q : ℝ) ^ 3 / 8 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [cross]
  split_ifs with ha
  · rw [norm_zero]; positivity
  · have h1 := norm_entry_le hq h a w
    have h2 := norm_entry_le hq h w a
    rw [R0_apply, if_neg ha, if_neg fun h => ha h.1, sub_zero, sub_zero] at h1
    rw [R0_apply, if_neg (Ne.symm ha), if_neg fun h => ha h.2, sub_zero, sub_zero] at h2
    have h3 : ‖star (sg k) * R a w + sg k * R w a‖ ≤ ‖R a w‖ + ‖R w a‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star_sg, norm_sg, one_mul, one_mul]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    have h4 : (q : ℝ) ^ 5 * ‖star (sg k) * R a w + sg k * R w a‖ ≤ (q : ℝ) ^ 3 / 4 := by
      calc (q : ℝ) ^ 5 * ‖star (sg k) * R a w + sg k * R w a‖ ≤ (q : ℝ) ^ 5 * (‖R a w‖ + ‖R w a‖) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (q : ℝ) ^ 3 / 8 * (8 * (q : ℝ) ^ 2 * ‖R a w‖ + 8 * (q : ℝ) ^ 2 * ‖R w a‖) := by ring
        _ ≤ (q : ℝ) ^ 3 / 8 * (1 + 1) := by gcongr
        _ = (q : ℝ) ^ 3 / 4 := by ring
    linarith

theorem norm_eta_cross_le (a : Fin q) (k : Fin 4) : ‖η ^ 2 * cross w R a k‖ ≤ 1 / 16 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [norm_mul, norm_pow]
  have h1 := norm_cross_le hq h a k
  calc ‖η‖ ^ 2 * ‖cross w R a k‖ ≤ ‖η‖ ^ 2 * ((q : ℝ) ^ 3 / 8) := by gcongr
    _ = (2 * (q : ℝ) ^ 3 * ‖η‖ ^ 2) / 16 := by ring
    _ ≤ 1 / 16 := by linarith [h.eta]

theorem norm_eta_cross_le' (a : Fin q) (k : Fin 4) : ‖η ^ 2 * cross w R a k‖ ≤ 1 / 2 :=
  (norm_eta_cross_le hq h a k).trans (by norm_num)

theorem norm_bb_le (a : Fin q) (k : Fin 4) : ‖bb w η R a k‖ ≤ (q : ℝ) ^ 3 / 8 := by
  have h1 := half_le_norm_al_sq (norm_eta_cross_le' hq h a k)
  have h2 : 1 / 2 ≤ ‖al (η ^ 2 * cross w R a k)‖ := by nlinarith [norm_nonneg (al (η ^ 2 * cross w R a k))]
  have h3 := norm_cross_le hq h a k
  rw [bb, norm_div, norm_div, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (cross w R a k)]

theorem norm_sS_le (a : Fin q) : ‖sS w η R a‖ ≤ (q : ℝ) ^ 3 / 32 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [sS, norm_mul, norm_pow]
  have h1 : ‖∑ k, bb w η R a k ^ 2‖ ≤ 4 * ((q : ℝ) ^ 3 / 8) ^ 2 := by
    refine (norm_sum_le_of_le _ (f := fun k => bb w η R a k ^ 2) (n := fun _ => ((q : ℝ) ^ 3 / 8) ^ 2)
      fun k _ => ?_).trans (le_of_eq ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_bb_le hq h a k) 2
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  calc ‖η‖ ^ 2 * ‖∑ k, bb w η R a k ^ 2‖ ≤ ‖η‖ ^ 2 * (4 * ((q : ℝ) ^ 3 / 8) ^ 2) := by gcongr
    _ = (2 * (q : ℝ) ^ 3 * ‖η‖ ^ 2) * ((q : ℝ) ^ 3 / 32) := by ring
    _ ≤ 1 * ((q : ℝ) ^ 3 / 32) := by gcongr; exact h.eta
    _ = (q : ℝ) ^ 3 / 32 := one_mul _

theorem norm_xX_le (a b : Fin q) : ‖xX w η R a b‖ ≤ 5 * (q : ℝ) ^ 3 / 32 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [xX]
  split_ifs with h1 h2
  · rw [norm_zero]; positivity
  · rw [not_or] at h1
    subst h2
    have h3 := norm_entry_le hq h a a
    rw [R0_apply, if_pos rfl, if_neg fun h => h1.1 h.1, sub_zero] at h3
    have h4 := norm_sS_le hq h a
    have e : (q : ℂ) ^ 5 * R a a - (sS w η R a + (q : ℂ) ^ 4) = (q : ℂ) ^ 5 * (R a a - (q : ℂ)⁻¹) -
      sS w η R a := by
      field_simp
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h5 : (q : ℝ) ^ 5 * ‖R a a - (q : ℂ)⁻¹‖ ≤ (q : ℝ) ^ 3 / 8 := by
      calc (q : ℝ) ^ 5 * ‖R a a - (q : ℂ)⁻¹‖ = (q : ℝ) ^ 3 / 8 *
          (8 * (q : ℝ) ^ 2 * ‖R a a - (q : ℂ)⁻¹‖) := by ring
        _ ≤ (q : ℝ) ^ 3 / 8 * 1 := by gcongr
        _ = (q : ℝ) ^ 3 / 8 := mul_one _
    linarith
  · rw [not_or] at h1
    have h3 := norm_entry_le hq h a b
    rw [R0_apply, if_neg h2, if_neg fun h => h1.1 h.1, sub_zero, sub_zero] at h3
    rw [sub_zero, norm_mul, norm_pow, Complex.norm_natCast]
    calc (q : ℝ) ^ 5 * ‖R a b‖ = (q : ℝ) ^ 3 / 8 * (8 * (q : ℝ) ^ 2 * ‖R a b‖) := by ring
      _ ≤ (q : ℝ) ^ 3 / 8 * 1 := by gcongr
      _ ≤ 5 * (q : ℝ) ^ 3 / 32 := by
        have : 0 < (q : ℝ) ^ 3 := by positivity
        linarith

theorem norm_lam_sub_le (a b : Fin q) (k : Fin 4) :
    ‖lam w η R a b k - (q : ℂ) ^ 3 / 8‖ ≤ (q : ℝ) ^ 3 / 16 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := norm_xX_le hq h a b
  have h2 := norm_xX_le hq h b a
  rw [lam, add_sub_cancel_left, norm_div, Complex.norm_ofNat]
  have h3 : ‖sg k * xX w η R a b + star (sg k) * xX w η R b a‖ ≤ ‖xX w η R a b‖ + ‖xX w η R b a‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star_sg, norm_sg, one_mul, one_mul]
  have h4 : 0 < (q : ℝ) ^ 3 := by positivity
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem norm_lam_le (a b : Fin q) (k : Fin 4) : ‖lam w η R a b k‖ ≤ 3 * (q : ℝ) ^ 3 / 16 := by
  have h1 := norm_lam_sub_le hq h a b k
  have h2 : ‖lam w η R a b k‖ ≤ ‖lam w η R a b k - (q : ℂ) ^ 3 / 8‖ + ‖(q : ℂ) ^ 3 / 8‖ := by
    have := norm_add_le (lam w η R a b k - (q : ℂ) ^ 3 / 8) ((q : ℂ) ^ 3 / 8)
    rwa [sub_add_cancel] at this
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat] at h2
  linarith

theorem norm_ratio_le (a b : Fin q) (k : Fin 4) : ‖lam w η R a b k / ((q : ℂ) ^ 3 / 8) - 1‖ ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqC : (q : ℂ) ^ 3 / 8 ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    positivity
  have h1 := norm_lam_sub_le hq h a b k
  rw [div_sub_one hqC, norm_div, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat,
    div_le_iff₀ (by positivity)]
  linarith

omit hq h in
theorem nu_le (e : Ev q) : nu w e ≤ 4 := by
  have h1 : ∀ a, ∑ i, ‖pv w a i‖ ^ 2 ≤ 1 := fun a => by
    rw [pv]
    split_ifs with ha
    · simp
    · rw [sum_eq_single a (fun i _ hi => by rw [Pi.single_apply, if_neg hi, norm_zero, zero_pow two_ne_zero])
        (by simp)]
      simp
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
  · simp only [nu, dir, Pi.smul_apply, smul_eq_mul, norm_mul, norm_sg, one_mul]
    linarith [h1 a]
  · have h2 : ∀ i, ‖dir w (.inr (a, b, k)) i‖ ^ 2 ≤ 2 * ‖pv w a i‖ ^ 2 + 2 * ‖pv w b i‖ ^ 2 := fun i => by
      have h3 : ‖dir w (.inr (a, b, k)) i‖ ≤ ‖pv w a i‖ + ‖pv w b i‖ := by
        rw [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_sg, one_mul]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖pv w a i‖ - ‖pv w b i‖)]
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [h1 a, h1 b]

omit hq h in
theorem nu_nonneg (e : Ev q) : 0 ≤ nu w e := sum_nonneg fun _ _ => sq_nonneg _

theorem norm_weight_le (a b : Fin q) (k : Fin 4) :
    ‖η ^ 2 * lam w η R a b k * nu w (.inr (a, b, k))‖ ≤ 3 / 8 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 := norm_lam_le hq h a b k
  have h2 := nu_le (w := w) (.inr (a, b, k))
  have h3 := nu_nonneg (w := w) (.inr (a, b, k))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h3]
  calc ‖η‖ ^ 2 * ‖lam w η R a b k‖ * nu w (.inr (a, b, k)) ≤ ‖η‖ ^ 2 * (3 * (q : ℝ) ^ 3 / 16) * 4 := by gcongr
    _ = (2 * (q : ℝ) ^ 3 * ‖η‖ ^ 2) * (3 / 8) := by ring
    _ ≤ 1 * (3 / 8) := by gcongr; exact h.eta
    _ = 3 / 8 := one_mul _

omit hq h in
theorem norm_ph (e : Ev q) (c : Fin q) : ‖ph e c‖ = 1 := by
  rcases e with e | e
  · exact norm_one
  · rw [ph, norm_pow, norm_clockRoot, one_pow]

omit hq h in
theorem evVec_apply_self (c : Fin q) (e : Ev q) : evVec w η R c e w = coA w η R e := by
  rw [evVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dir_apply_self, Pi.single_eq_same]
  simp

omit hq h in
theorem evVec_apply_of_ne (c : Fin q) (e : Ev q) {i : Fin q} (hi : i ≠ w) :
    evVec w η R c e i = ph e c * (η * coB w η R e) * dir w e i := by
  rw [evVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, if_neg hi]
  simp

omit hq h in
theorem vnorm_evVec_sq (c : Fin q) (e : Ev q) :
    vnorm (evVec w η R c e) ^ 2 = ‖coA w η R e‖ ^ 2 + ‖η * coB w η R e‖ ^ 2 * nu w e := by
  rw [vnorm_sq, nu, ← add_sum_erase univ _ (mem_univ w), evVec_apply_self,
    ← add_sum_erase univ (fun i => ‖dir w e i‖ ^ 2) (mem_univ w), dir_apply_self, norm_zero,
    zero_pow two_ne_zero, zero_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [evVec_apply_of_ne c e (ne_of_mem_erase hi), norm_mul, norm_mul, norm_ph, one_mul, mul_pow]

/-- The product with `η` of the coefficient for an event of the first kind. -/
theorem eta_mul_coB_inl (a : Fin q) (k : Fin 4) :
    η * coB w η R (.inl (a, k)) = be (η ^ 2 * cross w R a k) := by
  rw [coB, bb, be]
  ring

omit h in
theorem coB_inr_sq (a b : Fin q) (k : Fin 4) : coB w η R (.inr (a, b, k)) ^ 2 = lam w η R a b k := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  rw [coB, mul_pow, cs_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

theorem norm_coA_inr_le (a b : Fin q) (k : Fin 4) : ‖coA w η R (.inr (a, b, k))‖ ^ 2 ≤ 11 / 8 := by
  rw [coA]
  refine (norm_cs_sq_le _).trans ?_
  rw [norm_neg]
  linarith [norm_weight_le hq h a b k]

theorem norm_coB_inr_le (a b : Fin q) (k : Fin 4) :
    ‖η * coB w η R (.inr (a, b, k))‖ ^ 2 * nu w (.inr (a, b, k)) ≤ 3 / 8 := by
  have h1 := norm_weight_le hq h a b k
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nu_nonneg _)] at h1
  rwa [norm_mul, mul_pow, ← norm_pow (coB _ _ _ _), coB_inr_sq hq, ← norm_pow]

/-- The vectors are bounded. -/
theorem vnorm_evVec_le (c : Fin q) (e : Ev q) : vnorm (evVec w η R c e) ≤ 2 := by
  have h0 : vnorm (evVec w η R c e) ^ 2 ≤ 2 ^ 2 := by
    rw [vnorm_evVec_sq]
    rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
    · have h1 := norm_al_sq_le (norm_eta_cross_le' hq h a k)
      have h2 := norm_be_le (norm_eta_cross_le' hq h a k)
      have h3 := norm_eta_cross_le hq h a k
      rw [eta_mul_coB_inl hq h, coA]
      have h4 : ‖be (η ^ 2 * cross w R a k)‖ ^ 2 ≤ (1 / 16) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2
      have h5 := mul_le_mul h4 (nu_le (w := w) (.inl (a, k))) (nu_nonneg _) (by norm_num)
      linarith
    · linarith [norm_coA_inr_le hq h a b k, norm_coB_inr_le hq h a b k]
  exact (sq_le_sq₀ (vnorm_nonneg _) (by norm_num)).mp h0

theorem norm_eta_le_one : ‖η‖ ≤ 1 := by
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h1 := h.eta
  have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq0
  nlinarith [norm_nonneg η, sq_nonneg ‖η‖]

omit hq h in
theorem one_le_norm_cs_add_one (z : ℂ) : 1 ≤ ‖cs z + 1‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re]
  linarith [re_cs_nonneg z]

theorem evVec_eq (c : Fin q) (e : Ev q) :
    evVec w η R c e = Pi.single w 1 + η • evPart w η R c e := by
  have key : ∀ {A x : ℂ}, A + 1 ≠ 0 → A ^ 2 - 1 = η * x → A = 1 + η * (x / (A + 1)) := fun {A x} h1 h2 => by
    field_simp
    linear_combination h2
  have hA : coA w η R e = 1 + η * coG w η R e := by
    rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
    · refine key (norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_cs_add_one _))) ?_
      have h1 := al_sq_add_be_sq (norm_eta_cross_le' hq h a k)
      rw [← eta_mul_coB_inl hq h, coB] at h1
      rw [coA]
      linear_combination h1
    · refine key (norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_cs_add_one _))) ?_
      rw [coA, cs_sq]
      ring
  rw [evVec, evPart, hA, add_smul, one_smul, smul_add, smul_smul, smul_smul, add_assoc]
  congr 3
  ring

/-- The first-order part is bounded. -/
theorem vnorm_evPart_le (c : Fin q) (e : Ev q) : vnorm (evPart w η R c e) ≤ 2 * (q : ℝ) ^ 3 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hη1 := norm_eta_le_one hq h
  have hη0 := norm_nonneg η
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
  have hs : vnorm (Pi.single w (1 : ℂ)) = 1 := by
    refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [vnorm_sq, one_pow, sum_eq_single w (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hd : vnorm (dir w e) ≤ 2 := by
    have : vnorm (dir w e) ^ 2 ≤ 2 ^ 2 := by
      rw [vnorm_sq]
      exact (nu_le (w := w) e).trans (by norm_num)
    exact (sq_le_sq₀ (vnorm_nonneg _) (by norm_num)).mp this
  have h2 : vnorm (evPart w η R c e) ≤ ‖coG w η R e‖ + 2 * ‖coB w η R e‖ := by
    rw [evPart]
    refine (vnorm_add_le _ _).trans ?_
    rw [vnorm_smul, vnorm_smul, hs, norm_mul, norm_ph, one_mul, mul_one]
    have := mul_le_mul_of_nonneg_left hd (norm_nonneg (coB w η R e))
    linarith
  refine h2.trans ?_
  have hdiv : ∀ {x z : ℂ} {m : ℝ}, ‖x‖ ≤ m → ‖x / (cs z + 1)‖ ≤ m := fun {x z m} hx => by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (one_le_norm_cs_add_one z)).trans hx
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
  · have h3 := norm_bb_le hq h a k
    have h4 : ‖coG w η R (.inl (a, k))‖ ≤ (q : ℝ) ^ 3 / 8 := by
      refine hdiv ?_
      rw [norm_neg, norm_mul, norm_pow, norm_pow]
      calc ‖η‖ ^ 3 * ‖bb w η R a k‖ ^ 2 ≤ ‖η‖ ^ 2 * 1 * ((q : ℝ) ^ 3 / 8) ^ 2 := by
            have : ‖η‖ ^ 3 ≤ ‖η‖ ^ 2 * 1 := by
              rw [pow_succ]; exact mul_le_mul_of_nonneg_left hη1 (sq_nonneg _)
            gcongr
        _ = (2 * (q : ℝ) ^ 3 * ‖η‖ ^ 2) * ((q : ℝ) ^ 3 / 128) := by ring
        _ ≤ 1 * ((q : ℝ) ^ 3 / 128) := by gcongr; exact h.eta
        _ ≤ (q : ℝ) ^ 3 / 8 := by linarith
    have h5 : ‖coB w η R (.inl (a, k))‖ ≤ (q : ℝ) ^ 3 / 8 := by
      rw [coB, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hη1).trans h3
    linarith
  · have h4 := norm_lam_le hq h a b k
    have h5 := nu_le (w := w) (.inr (a, b, k))
    have h6 : ‖coG w η R (.inr (a, b, k))‖ ≤ 3 * (q : ℝ) ^ 3 / 4 := by
      refine hdiv ?_
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (nu_nonneg _)]
      calc ‖η‖ * ‖lam w η R a b k‖ * nu w (.inr (a, b, k)) ≤ 1 * (3 * (q : ℝ) ^ 3 / 16) * 4 := by
            have := nu_nonneg (w := w) (.inr (a, b, k))
            gcongr
        _ = 3 * (q : ℝ) ^ 3 / 4 := by ring
    have h7 : ‖coB w η R (.inr (a, b, k))‖ ≤ (q : ℝ) ^ 3 / 2 := by
      have h8 : ‖coB w η R (.inr (a, b, k))‖ ^ 2 ≤ ((q : ℝ) ^ 3 / 2) ^ 2 := by
        rw [← norm_pow, coB_inr_sq hq]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h8
    linarith

end Bounds

/-! ### Real parameters -/

section Real
variable {w R} {η : ℝ} (hq : 2 ≤ q) (h : Near w (η : ℂ) R) (hR : R.IsHermitian)

include hR

theorem star_entry (i j : Fin q) : star (R i j) = R j i := by
  rw [← conjTranspose_apply, hR.eq]

theorem star_cross (a : Fin q) (k : Fin 4) : star (cross w R a k) = cross w R a k := by
  rw [cross]
  split_ifs
  · exact star_zero _
  · rw [star_div₀, star_mul', star_add, star_mul', star_mul', star_star, star_entry hR, star_entry hR,
      star_pow]
    simp only [star_natCast, star_ofNat]
    ring

include hq h

theorem star_be (a : Fin q) (k : Fin 4) :
    star (be ((η : ℂ) ^ 2 * cross w R a k)) = be ((η : ℂ) ^ 2 * cross w R a k) := by
  have h1 := be_conj (norm_eta_cross_le' hq h a k)
  rw [Complex.star_def, h1]
  congr 1
  rw [map_mul, map_pow, Complex.conj_ofReal]
  congr 1
  exact star_cross hR a k

theorem star_al (a : Fin q) (k : Fin 4) :
    star (al ((η : ℂ) ^ 2 * cross w R a k)) = al ((η : ℂ) ^ 2 * cross w R a k) := by
  have h1 := al_conj (norm_eta_cross_le' hq h a k)
  rw [Complex.star_def, h1]
  congr 1
  rw [map_mul, map_pow, Complex.conj_ofReal]
  congr 1
  exact star_cross hR a k

theorem star_bb (a : Fin q) (k : Fin 4) : star (bb w (η : ℂ) R a k) = bb w (η : ℂ) R a k := by
  rw [bb, star_div₀, star_div₀, star_al hq h hR, star_cross hR, star_ofNat]

theorem star_sS (a : Fin q) : star (sS w (η : ℂ) R a) = sS w (η : ℂ) R a := by
  rw [sS, star_mul', star_pow, star_sum]
  congr 1
  · rw [Complex.star_def, Complex.conj_ofReal]
  · exact sum_congr rfl fun k _ => by rw [star_pow, star_bb hq h hR]

theorem star_xX (a b : Fin q) : star (xX w (η : ℂ) R a b) = xX w (η : ℂ) R b a := by
  rw [xX, xX]
  by_cases h1 : a = w ∨ b = w
  · rw [if_pos h1, if_pos h1.symm, star_zero]
  · rw [if_neg h1, if_neg (show ¬ (b = w ∨ a = w) from fun h => h1 h.symm), star_sub, star_mul', star_pow,
      star_natCast, star_entry hR]
    congr 1
    by_cases h2 : a = b
    · subst h2
      rw [if_pos rfl, star_add, star_sS hq h hR, star_pow, star_natCast]
    · rw [if_neg h2, if_neg (Ne.symm h2), star_zero]

theorem star_lam (a b : Fin q) (k : Fin 4) : star (lam w (η : ℂ) R a b k) = lam w (η : ℂ) R a b k := by
  rw [lam, star_add, star_div₀, star_div₀, star_add, star_mul', star_mul', star_star, star_xX hq h hR,
    star_xX hq h hR, star_pow, star_natCast, star_ofNat]
  ring

theorem star_coA (e : Ev q) : star (coA w (η : ℂ) R e) = coA w (η : ℂ) R e := by
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
  · exact star_al hq h hR a k
  · rw [coA, Complex.star_def, cs_conj (by rw [norm_neg]; linarith [norm_weight_le hq h a b k])]
    congr 1
    rw [map_neg, map_mul, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 3
    exact star_lam hq h hR a b k

theorem star_coB (e : Ev q) : star (coB w (η : ℂ) R e) = coB w (η : ℂ) R e := by
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
  · rw [coB, star_mul', star_bb hq h hR]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
  · rw [coB, star_mul']
    congr 1
    · rw [Complex.star_def, Complex.conj_ofReal]
    · rw [Complex.star_def, cs_conj ((norm_ratio_le hq h a b k).trans_lt (by norm_num))]
      congr 1
      rw [map_sub, map_div₀, map_one, map_div₀, map_pow, map_natCast, map_ofNat]
      congr 2
      exact star_lam hq h hR a b k

omit hq h hR in
/-- The square of a real number that is given as a complex number. -/
theorem norm_sq_of_star {z : ℂ} (hz : star z = z) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z ^ 2 := by
  have h1 := Complex.mul_conj' z
  rw [Complex.star_def] at hz
  rw [hz] at h1
  push_cast
  rw [← h1, sq]

theorem star_eta_coB (e : Ev q) : star ((η : ℂ) * coB w (η : ℂ) R e) = (η : ℂ) * coB w (η : ℂ) R e := by
  rw [star_mul', star_coB hq h hR]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]

omit hq h hR in
theorem sum_combine {ι : Type*} [Fintype ι] (c κ : ℂ) (P Q S T : ι → ι → ℂ) :
    ∑ a, ∑ b, c * (κ * (P a b + Q a b) + (S a b + T a b) / 2) =
      c * (κ * (∑ a, ∑ b, P a b + ∑ a, ∑ b, Q a b) + (∑ a, ∑ b, S a b + ∑ a, ∑ b, T a b) / 2) := by
  simp only [mul_add, add_div, sum_add_distrib, ← mul_sum, ← sum_div]

/-- The vectors of the events are unit vectors. -/
theorem vnorm_evVec (c : Fin q) (e : Ev q) : vnorm (evVec w (η : ℂ) R c e) = 1 := by
  refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
  rw [one_pow, vnorm_evVec_sq]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_add, Complex.ofReal_mul, norm_sq_of_star (star_coA hq h hR e),
    norm_sq_of_star (star_eta_coB hq h hR e), Complex.ofReal_one]
  rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
  · rw [eta_mul_coB_inl hq h, coA]
    by_cases ha : a = w
    · have h1 : cross w R a k = 0 := by rw [cross, if_pos ha]
      rw [h1, mul_zero, al_zero, be_zero]
      ring
    · have h1 : nu w (.inl (a, k)) = 1 := by
        rw [nu, sum_eq_single a (fun i _ hi => ?_) (by simp)]
        · simp only [dir, pv, if_neg ha, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            norm_sg, one_pow]
        · simp only [dir, pv, if_neg ha, Pi.smul_apply, Pi.single_apply, if_neg hi, smul_zero, norm_zero]
          norm_num
      rw [h1, Complex.ofReal_one, mul_one]
      exact al_sq_add_be_sq (norm_eta_cross_le' hq h a k)
  · rw [mul_pow, coB_inr_sq hq, coA, cs_sq]
    ring

/-- The matrix elements off `w` of the sum of the projectors. -/
theorem sum_weights {i j : Fin q} (hi : i ≠ w) (hj : j ≠ w) :
    ∑ e : Ev q, ((η : ℂ) * coB w (η : ℂ) R e) ^ 2 * (dir w e i * star (dir w e j)) =
      (η : ℂ) ^ 2 * ((q : ℂ) ^ 5 * R i j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  -- the events of the first kind
  have h1 : ∑ a : Fin q, ∑ k : Fin 4, ((η : ℂ) * coB w (η : ℂ) R (.inl (a, k))) ^ 2 *
      (dir w (.inl (a, k)) i * star (dir w (.inl (a, k)) j)) =
      (η : ℂ) ^ 2 * if i = j then sS w (η : ℂ) R i else 0 := by
    have h2 : ∀ a k, ((η : ℂ) * coB w (η : ℂ) R (.inl (a, k))) ^ 2 *
        (dir w (.inl (a, k)) i * star (dir w (.inl (a, k)) j)) =
        if a = i then (if i = j then (η : ℂ) ^ 4 * bb w (η : ℂ) R i k ^ 2 else 0) else 0 := fun a k => by
      simp only [dir, Pi.smul_apply, smul_eq_mul, star_mul', pv_apply_of_ne w hi, pv_apply_of_ne w hj, coB]
      have h3 := star_sg_mul_self k
      by_cases h4 : a = i
      · subst h4
        by_cases h5 : a = j
        · subst h5
          simp only [if_true, mul_one, star_one]
          linear_combination (η : ℂ) ^ 4 * bb w (η : ℂ) R a k ^ 2 * h3
        · simp [h5]
      · simp [h4]
    simp only [h2]
    rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
    by_cases h5 : i = j
    · simp only [h5, if_true]
      rw [sS, ← mul_sum]
      ring
    · simp [h5]
  -- the events of the second kind
  have h6 : ∑ a : Fin q, ∑ b : Fin q, ∑ k : Fin 4, ((η : ℂ) * coB w (η : ℂ) R (.inr (a, b, k))) ^ 2 *
      (dir w (.inr (a, b, k)) i * star (dir w (.inr (a, b, k)) j)) =
      (η : ℂ) ^ 2 * ((if i = j then (q : ℂ) ^ 4 else 0) + xX w (η : ℂ) R i j) := by
    have h7 : ∀ a b, ∑ k : Fin 4, ((η : ℂ) * coB w (η : ℂ) R (.inr (a, b, k))) ^ 2 *
        (dir w (.inr (a, b, k)) i * star (dir w (.inr (a, b, k)) j)) =
        (η : ℂ) ^ 2 * (4 * ((q : ℂ) ^ 3 / 8) * ((if a = i then 1 else 0) * (if a = j then 1 else 0) +
          (if b = i then 1 else 0) * (if b = j then 1 else 0)) +
          (xX w (η : ℂ) R a b * ((if a = i then 1 else 0) * (if b = j then 1 else 0)) +
            xX w (η : ℂ) R b a * ((if b = i then 1 else 0) * (if a = j then 1 else 0))) / 2) := fun a b => by
      rw [← sum_four, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow, coB_inr_sq hq, lam]
      simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul', pv_apply_of_ne w hi,
        pv_apply_of_ne w hj]
      have h8 : ∀ p : Prop, ∀ [Decidable p], star (if p then (1 : ℂ) else 0) = if p then 1 else 0 :=
        fun p _ => by
        split_ifs <;> simp
      rw [h8, h8]
      ring
    simp only [h7]
    rw [sum_combine]
    have e1 : ∀ a b : Fin q, (if a = i then (1 : ℂ) else 0) * (if a = j then 1 else 0) =
        if a = i then (if i = j then 1 else 0) else 0 := fun a _ => by
      by_cases h9 : a = i
      · subst h9; simp
      · simp [h9]
    have e2 : ∑ a : Fin q, ∑ _b : Fin q, (if a = i then (1 : ℂ) else 0) * (if a = j then 1 else 0) =
        if i = j then (q : ℂ) else 0 := by
      simp only [e1 _ i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_sum, sum_ite_eq' univ, if_pos (mem_univ _)]
      split_ifs <;> simp
    have e3 : ∑ _a : Fin q, ∑ b : Fin q, (if b = i then (1 : ℂ) else 0) * (if b = j then 1 else 0) =
        if i = j then (q : ℂ) else 0 := by
      rw [sum_comm, e2]
    have e4 : ∑ a : Fin q, ∑ b : Fin q, xX w (η : ℂ) R a b * ((if a = i then 1 else 0) *
      (if b = j then 1 else 0)) =
        xX w (η : ℂ) R i j := by
      rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp), sum_eq_single j (fun b _ hb => by simp [hb])
        (by simp)]
      simp
    have e5 : ∑ a : Fin q, ∑ b : Fin q, xX w (η : ℂ) R b a * ((if b = i then 1 else 0) *
      (if a = j then 1 else 0)) =
        xX w (η : ℂ) R i j := by
      rw [sum_comm, e4]
    rw [e2, e3, e4, e5]
    split_ifs <;> ring
  rw [h1, h6, xX, if_neg (show ¬ (i = w ∨ j = w) from fun h => h.elim hi hj)]
  split_ifs <;> ring

/-- The matrix elements between `w` and the other letters. -/
theorem sum_cross {i : Fin q} (hi : i ≠ w) :
    ∑ a : Fin q, ∑ k : Fin 4, (η : ℂ) * coB w (η : ℂ) R (.inl (a, k)) * coA w (η : ℂ) R (.inl (a, k)) *
      dir w (.inl (a, k)) i = (η : ℂ) ^ 2 * ((q : ℂ) ^ 5 * R i w) := by
  have h1 : ∀ a k, (η : ℂ) * coB w (η : ℂ) R (.inl (a, k)) * coA w (η : ℂ) R (.inl (a, k)) *
      dir w (.inl (a, k)) i = if a = i then (η : ℂ) ^ 2 * cross w R i k / 2 * sg k else 0 := fun a k => by
    rw [eta_mul_coB_inl hq h, coA, be_mul_al (norm_eta_cross_le' hq h a k), dir, Pi.smul_apply, smul_eq_mul,
      pv_apply_of_ne w hi]
    by_cases h2 : a = i
    · subst h2; simp
    · simp [h2]
  simp only [h1]
  rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp only [if_true, cross, if_neg hi]
  have h2 := sum_four (0 : ℂ) (R w i) (R i w) 0 1 1 0
  obtain ⟨g0, g1, g2, g3⟩ := sg_values
  obtain ⟨g0', g1', g2', g3'⟩ := star_sg_values
  rw [Fin.sum_univ_four, g0', g1', g2', g3', g0, g1, g2, g3]
  linear_combination ((η : ℂ) ^ 2 * (q : ℂ) ^ 5 * (R w i - R i w) / 2) * I_sq

end Real

/-! ### The frame -/

/-- The events are numbered by words of five letters. -/
def number (q : ℕ) : Ev q → Word (Fin 5) q := by
  classical exact if h : Nonempty (Ev q ↪ Word (Fin 5) q) then h.some else
    fun e _ => match e with | .inl (a, _) => a | .inr (a, _, _) => a

theorem number_injective (hq : 2 ≤ q) : Function.Injective (number q) := by
  have h : Nonempty (Ev q ↪ Word (Fin 5) q) := Function.Embedding.nonempty_of_card_le (by
    simp only [Ev, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have h1 : q * 4 ≤ q ^ 3 := by
      calc q * 4 ≤ q * q ^ 2 := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hq 2)
        _ = q ^ 3 := by ring
    have h2 : q * (q * 4) ≤ q ^ 4 := by
      calc q * (q * 4) ≤ q * q ^ 3 := Nat.mul_le_mul_left q h1
        _ = q ^ 4 := by ring
    have h3 : q ^ 3 * 1 + q ^ 3 * q ≤ q ^ 5 := by
      calc q ^ 3 * 1 + q ^ 3 * q = q ^ 3 * (1 + q) := by ring
        _ ≤ q ^ 3 * q ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = q ^ 5 := by ring
    calc q * 4 + q * (q * 4) ≤ q ^ 3 * 1 + q ^ 3 * q := Nat.add_le_add (by omega) (h2.trans_eq (by ring))
      _ ≤ q ^ 5 := h3)
  rw [number, dif_pos h]
  exact h.some.injective

/-- The first-order part of the frame. -/
def letterPart (u : Word (Fin 6) q) : Fin q → ℂ := by
  classical exact if h : ∃ e, number q e = Fin.tail u then evPart w η R (u 0) h.choose else 0

/-- **The frame near the letter `w`**, for the density `|w⟩⟨w| + η² R`. The first letter of `u` averages the
phases, and the other five letters choose the event. For all other words the vector is the letter `w`. -/
def letterFrame (u : Word (Fin 6) q) : Fin q → ℂ := Pi.single w 1 + η • letterPart w η R u

variable {w η R}

theorem letterFrame_cases (hq : 2 ≤ q) (h : Near w η R) (u : Word (Fin 6) q) :
    (∃ e, letterFrame w η R u = evVec w η R (u 0) e) ∨ letterFrame w η R u = Pi.single w 1 := by
  rw [letterFrame, letterPart]
  split_ifs with h1
  · exact .inl ⟨_, (evVec_eq hq h _ _).symm⟩
  · right
    rw [smul_zero, add_zero]

theorem letterFrame_cons (hq : 2 ≤ q) (h : Near w η R) (c : Fin q) (e : Ev q) :
    letterFrame w η R (Fin.cons c (number q e) : Word (Fin 6) q) = evVec w η R c e := by
  have h2 : ∃ e', number q e' = Fin.tail (Fin.cons c (number q e) : Word (Fin 6) q) :=
      ⟨e, by rw [Fin.tail_cons]⟩
  have h1 : number q h2.choose = number q e := h2.choose_spec.trans (Fin.tail_cons _ _)
  rw [letterFrame, letterPart, dif_pos h2, number_injective hq h1, Fin.cons_zero, evVec_eq hq h]

/-- Sums over all words of a function that vanishes at the letter `w`. -/
theorem sum_letterFrame (hq : 2 ≤ q) (h : Near w η R) {Ψ : (Fin q → ℂ) → ℂ} (h0 : Ψ (Pi.single w 1) = 0) :
    ∑ u, Ψ (letterFrame w η R u) = ∑ c, ∑ e, Ψ (evVec w η R c e) := by
  classical
  rw [← (Fin.consEquiv fun _ : Fin 6 => Fin q).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  refine (Fintype.sum_of_injective (number q) (number_injective hq) _ _ (fun n hn => ?_) fun e => ?_).symm
  · have h1 : letterFrame w η R (Fin.cons c n : Word (Fin 6) q) = Pi.single w 1 := by
      rw [letterFrame, letterPart, dif_neg, smul_zero, add_zero]
      rintro ⟨e, he⟩
      rw [Fin.tail_cons] at he
      exact hn ⟨e, he⟩
    change Ψ (letterFrame w η R (Fin.cons c n : Word (Fin 6) q)) = 0
    rw [h1, h0]
  · change _ = Ψ (letterFrame w η R (Fin.cons c (number q e) : Word (Fin 6) q))
    rw [letterFrame_cons hq h]

theorem sum_clock (hq : 2 ≤ q) : ∑ c : Fin q, clockRoot q ^ (c : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range fun i => clockRoot q ^ i]
  exact (Complex.isPrimitiveRoot_exp q (by omega)).geom_sum_eq_zero (by omega)

/-- **The frame of a density near the letter `w`.** -/
theorem isFrame_letterFrame (hq : 2 ≤ q) {η : ℝ} (h : Near w (η : ℂ) R) (hR : R.IsHermitian)
    (htr : trace R = 0) :
    IsFrame (letterFrame w (η : ℂ) R) (Matrix.single w w 1 + (η : ℂ) ^ 2 • R) := by
  have hs : vnorm (Pi.single w (1 : ℂ)) = 1 := by
    refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [vnorm_sq, one_pow, sum_eq_single w (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hunit : ∀ u, vnorm (letterFrame w (η : ℂ) R u) = 1 := fun u => by
    rcases letterFrame_cases hq h u with ⟨e, he⟩ | he
    · rw [he, vnorm_evVec hq h hR]
    · rw [he, hs]
  refine ⟨hunit, ?_⟩
  set S : Matrix (Fin q) (Fin q) ℂ := ∑ u, ket (letterFrame w (η : ℂ) R u) with hS
  have hSe : ∀ i j, S i j = ∑ u, letterFrame w (η : ℂ) R u i * star (letterFrame w (η : ℂ) R u j) :=
      fun i j => by
    rw [hS, Matrix.sum_apply]
    rfl
  -- off the letter `w`
  have h1 : ∀ i j, i ≠ w → j ≠ w → S i j = (q : ℂ) ^ 6 * ((η : ℂ) ^ 2 * R i j) := fun i j hi hj => by
    rw [hSe, sum_letterFrame hq h (Ψ := fun v => v i * star (v j)) (by simp [hi])]
    have h2 : ∀ c : Fin q, ∀ e, evVec w (η : ℂ) R c e i * star (evVec w (η : ℂ) R c e j) =
        ((η : ℂ) * coB w (η : ℂ) R e) ^ 2 * (dir w e i * star (dir w e j)) := fun c e => by
      rw [evVec_apply_of_ne c e hi, evVec_apply_of_ne c e hj, star_mul', star_mul' (ph e c),
        star_eta_coB hq h hR]
      have h3 : ph e c * star (ph e c) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', norm_ph]; norm_num
      linear_combination ((η : ℂ) * coB w (η : ℂ) R e) ^ 2 * (dir w e i * star (dir w e j)) * h3
    simp only [h2, sum_weights hq h hR hi hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- between `w` and the other letters
  have h2 : ∀ i, i ≠ w → S i w = (q : ℂ) ^ 6 * ((η : ℂ) ^ 2 * R i w) := fun i hi => by
    rw [hSe, sum_letterFrame hq h (Ψ := fun v => v i * star (v w)) (by simp [hi]), sum_comm]
    have h3 : ∀ c : Fin q, ∀ e, evVec w (η : ℂ) R c e i * star (evVec w (η : ℂ) R c e w) =
        ph e c * ((η : ℂ) * coB w (η : ℂ) R e * coA w (η : ℂ) R e * dir w e i) := fun c e => by
      rw [evVec_apply_of_ne c e hi, evVec_apply_self, star_coA hq h hR]
      ring
    simp only [h3, ← sum_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [ph, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_clock hq, zero_mul,
      ← mul_sum]
    rw [sum_cross hq h hR hi]
    ring
  have hSH : S.IsHermitian := by
    rw [hS, IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun u _ => (ket_posSemidef _).1
  have h3 : ∀ i, i ≠ w → S w i = (q : ℂ) ^ 6 * ((η : ℂ) ^ 2 * R w i) := fun i hi => by
    rw [← hSH.eq, conjTranspose_apply, h2 i hi, star_mul', star_mul', star_entry hR, star_pow,
      star_pow, star_natCast,
      Complex.star_def, Complex.conj_ofReal]
  -- the trace
  have h4 : S w w = (q : ℂ) ^ 6 * (1 + (η : ℂ) ^ 2 * R w w) := by
    have h5 : trace S = (q : ℂ) ^ 6 := by
      rw [hS, trace_sum]
      simp only [trace_ket, hunit, one_pow, Complex.ofReal_one, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [trace, ← add_sum_erase univ _ (mem_univ w)] at h5
    rw [trace, ← add_sum_erase univ _ (mem_univ w)] at htr
    have h6 : ∑ i ∈ univ.erase w, S.diag i = (q : ℂ) ^ 6 * ((η : ℂ) ^ 2 * ∑ i ∈ univ.erase w, R.diag i) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i hi => h1 i i (ne_of_mem_erase hi) (ne_of_mem_erase hi)
    rw [h6] at h5
    simp only [diag_apply] at h5 htr
    linear_combination h5 - (q : ℂ) ^ 6 * (η : ℂ) ^ 2 * htr
  ext i j
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, single_apply, smul_eq_mul, smul_eq_mul]
  by_cases hi : i = w
  · by_cases hj : j = w
    · subst hi; subst hj
      rw [h4, if_pos ⟨rfl, rfl⟩]
    · subst hi
      rw [h3 j hj, if_neg fun h => hj h.2.symm, zero_add]
  · by_cases hj : j = w
    · subst hj
      rw [h2 i hi, if_neg fun h => hi h.1.symm, zero_add]
    · rw [h1 i j hi hj, if_neg fun h => hi h.1.symm, zero_add]

/-! ### Bounds and holomorphy -/

/-- The frame is bounded. -/
theorem vnorm_letterFrame_le (hq : 2 ≤ q) (h : Near w η R) (u : Word (Fin 6) q) :
    vnorm (letterFrame w η R u) ≤ 2 := by
  rcases letterFrame_cases hq h u with ⟨e, he⟩ | he
  · rw [he]
    exact vnorm_evVec_le hq h _ _
  · have hs : vnorm (Pi.single w (1 : ℂ)) = 1 := by
      refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
      rw [vnorm_sq, one_pow, sum_eq_single w (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rw [he, hs]
    exact one_le_two

theorem vnorm_letterPart_le (hq : 2 ≤ q) (h : Near w η R) (u : Word (Fin 6) q) :
    vnorm (letterPart w η R u) ≤ 2 * (q : ℝ) ^ 3 := by
  rw [letterPart]
  split_ifs with h1
  · exact vnorm_evPart_le hq h _ _
  · rw [vnorm_zero]
    positivity

/-- The first-order part is a holomorphic function of the parameters. -/
theorem differentiableAt_letterPart (hq : 2 ≤ q) {η : ℂ → ℂ} {R : ℂ → Matrix (Fin q) (Fin q) ℂ} {t : ℂ}
    (h : Near w (η t) (R t)) (hη : DifferentiableAt ℂ η t) (hR : ∀ i j, DifferentiableAt ℂ (fun t => R t i j)
      t)
    (u : Word (Fin 6) q) (i : Fin q) : DifferentiableAt ℂ (fun t => letterPart w (η t) (R t) u i) t := by
  have hcross : ∀ a k, DifferentiableAt ℂ (fun t => cross w (R t) a k) t := fun a k => by
    unfold cross
    split_ifs
    · exact differentiableAt_const _
    · exact ((((hR a w).const_mul _).add ((hR w a).const_mul _)).const_mul _).div_const _
  have hz : ∀ a k, DifferentiableAt ℂ (fun t => η t ^ 2 * cross w (R t) a k) t := fun a k =>
    (hη.pow 2).mul (hcross a k)
  have hal : ∀ a k, DifferentiableAt ℂ (fun t => al (η t ^ 2 * cross w (R t) a k)) t := fun a k =>
    DifferentiableAt.comp (g := al) (f := fun t => η t ^ 2 * cross w (R t) a k) t
      (differentiableAt_al (norm_eta_cross_le' hq h a k)) (hz a k)
  have hbb : ∀ a k, DifferentiableAt ℂ (fun t => bb w (η t) (R t) a k) t := fun a k =>
    ((hcross a k).div_const 2).div (hal a k) (al_ne_zero (norm_eta_cross_le' hq h a k))
  have hsS : ∀ a, DifferentiableAt ℂ (fun t => sS w (η t) (R t) a) t := fun a =>
    (hη.pow 2).mul (DifferentiableAt.fun_sum fun k _ => (hbb a k).pow 2)
  have hxX : ∀ a b, DifferentiableAt ℂ (fun t => xX w (η t) (R t) a b) t := fun a b => by
    unfold xX
    split_ifs
    · exact differentiableAt_const _
    · exact ((hR a b).const_mul _).sub ((hsS a).add_const _)
    · exact ((hR a b).const_mul _).sub (differentiableAt_const _)
  have hlam : ∀ a b k, DifferentiableAt ℂ (fun t => lam w (η t) (R t) a b k) t := fun a b k =>
    ((((hxX a b).const_mul _).add ((hxX b a).const_mul _)).div_const _).const_add _
  have hcs : ∀ a b k, DifferentiableAt ℂ (fun t => cs (-(η t ^ 2 * lam w (η t) (R t) a b k *
      nu w (.inr (a, b, k))))) t := fun a b k =>
    DifferentiableAt.comp (g := cs) (f := fun t => -(η t ^ 2 * lam w (η t) (R t) a b k *
      nu w (.inr (a, b, k)))) t
      (differentiableAt_cs (by rw [norm_neg]; linarith [norm_weight_le hq h a b k]))
      (((hη.pow 2).mul (hlam a b k)).mul_const _).neg
  have hne : ∀ z : ℂ, cs z + 1 ≠ 0 := fun z =>
    norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_cs_add_one z))
  have hG : ∀ e, DifferentiableAt ℂ (fun t => coG w (η t) (R t) e) t := fun e => by
    rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
    · exact ((hη.pow 3).mul ((hbb a k).pow 2)).neg.div ((hal a k).add_const 1) (hne _)
    · exact ((hη.mul (hlam a b k)).mul_const _).neg.div ((hcs a b k).add_const 1) (hne _)
  have hB : ∀ e, DifferentiableAt ℂ (fun t => coB w (η t) (R t) e) t := fun e => by
    rcases e with ⟨a, k⟩ | ⟨a, b, k⟩
    · exact hη.mul (hbb a k)
    · refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.comp (g := cs) (f := fun t => lam w (η t) (R t) a b k / ((q : ℂ) ^ 3 / 8) - 1) t
        (differentiableAt_cs ((norm_ratio_le hq h a b k).trans_lt (by norm_num)))
        (((hlam a b k).div_const _).sub_const 1)
  unfold letterPart
  split_ifs with h1
  · unfold evPart
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hG _).mul_const _).add (((hB _).const_mul _).mul_const _)
  · exact differentiableAt_const _

end Frame

/-! ### Power series -/

section Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Cauchy's estimate.** A function that is holomorphic and bounded by `M` on the closed disc of radius `T`
is a power series with coefficients of size at most `M / T ^ n`. -/
theorem exists_coeffs {F : ℂ → E} {T M : ℝ} (hT : 0 < T) (hF : ∀ t, ‖t‖ ≤ T → DifferentiableAt ℂ F t)
    (hM : ∀ t, ‖t‖ ≤ T → ‖F t‖ ≤ M) :
    ∃ a : ℕ → E, (∀ n, ‖a n‖ ≤ M / T ^ n) ∧ ∀ t, ‖t‖ < T → HasSum (fun n => t ^ n • a n) (F t) := by
  let r : NNReal := ⟨T, hT.le⟩
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 r) := fun t ht =>
    (hF t (by simpa using ht)).differentiableWithinAt
  have hs := hd.hasFPowerSeriesOnBall (show 0 < r from hT)
  refine ⟨fun n => (cauchyPowerSeries F 0 r).coeff n, fun n => ?_, fun t ht => ?_⟩
  · have h1 := norm_cauchyPowerSeries_le F 0 r n
    have h2 : ‖(cauchyPowerSeries F 0 r).coeff n‖ ≤ ‖cauchyPowerSeries F 0 r n‖ :=
      FormalMultilinearSeries.norm_apply_eq_norm_coef.ge
    refine h2.trans (h1.trans ?_)
    have h3 : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (circleMap 0 r θ)‖ ≤ 2 * Real.pi * M := by
      have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun θ => ‖F (circleMap 0 r θ)‖) fun θ _ => by
          rw [norm_norm]
          refine hM _ ?_
          rw [norm_circleMap_zero]
          exact (abs_of_pos hT).le
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at h4
      exact (le_abs_self _).trans (h4.trans_eq (mul_comm _ _))
    have h5 : |(r : ℝ)|⁻¹ ^ n = (T ^ n)⁻¹ := by
      rw [inv_pow]
      congr 2
      exact abs_of_pos hT
    rw [h5, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (circleMap 0 r θ)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = M := inv_mul_cancel_left₀ Real.two_pi_pos.ne' M
  · have h1 := hs.hasSum (y := t) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact_mod_cast (show ‖t‖₊ < r from ht))
    rw [zero_add] at h1
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using h1

end Series

/-- **The frame along a curve.** Let the noise amplitude `η t` and the relative deviation `R t` be holomorphic
on the closed disc of radius `T`, with values in the region of the frame. Then the vectors of the frame are
`|w⟩ + η t • ∑ t ^ n • a n`, with coefficients of size at most `2 q³ / T ^ n`. -/
theorem exists_letterPart_series {q : ℕ} (hq : 2 ≤ q) {w : Fin q} {η : ℂ → ℂ}
    {R : ℂ → Matrix (Fin q) (Fin q) ℂ} {T : ℝ} (hT : 0 < T) (h : ∀ t, ‖t‖ ≤ T → Near w (η t) (R t))
    (hη : ∀ t, ‖t‖ ≤ T → DifferentiableAt ℂ η t)
    (hR : ∀ t, ‖t‖ ≤ T → ∀ i j, DifferentiableAt ℂ (fun t => R t i j) t) (u : Word (Fin 6) q) :
    ∃ a : ℕ → Fin q → ℂ, (∀ n, vnorm (a n) ≤ 2 * (q : ℝ) ^ 3 / T ^ n) ∧
      ∀ t, ‖t‖ < T → HasSum (fun n => t ^ n • a n) (letterPart w (η t) (R t) u) := by
  let F : ℂ → EuclideanSpace ℂ (Fin q) := fun t => WithLp.toLp 2 (letterPart w (η t) (R t) u)
  obtain ⟨a, ha, hs⟩ := exists_coeffs (F := F) hT
    (fun t ht => (differentiableAt_euclidean (f := F)).mpr fun i =>
      differentiableAt_letterPart hq (h t ht) (hη t ht) (hR t ht) u i)
    fun t ht => vnorm_letterPart_le hq (h t ht) u
  refine ⟨fun n => WithLp.ofLp (a n), ha, fun t ht => ?_⟩
  have h1 := (hs t ht).mapL (EuclideanSpace.equiv (Fin q) ℂ : EuclideanSpace ℂ (Fin q) →L[ℂ] Fin q → ℂ)
  exact h1

end LetterFrames
end GibbsDepth
