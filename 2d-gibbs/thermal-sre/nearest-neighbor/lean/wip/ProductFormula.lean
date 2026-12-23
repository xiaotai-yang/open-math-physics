import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open PowerSeries Finset

namespace GibbsDepth
namespace ProductFormula

/-! ### Formal power series of products of exponentials -/

section Formal
variable {𝔸 : Type*} [Ring 𝔸]

/-- `f` and `g` have the same coefficients below the degree `p`. -/
def AgreeBelow (p : ℕ) (f g : 𝔸⟦X⟧) : Prop := ∀ m < p, coeff m f = coeff m g

theorem coeff_zero_mul' (f g : 𝔸⟦X⟧) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, sum_singleton]

/-- If `d` vanishes below `m`, only one term of the Cauchy product survives in degree `m`. -/
theorem coeff_mul_of_vanish_left {d g : 𝔸⟦X⟧} {m : ℕ} (hd : ∀ i < m, coeff i d = 0) :
    coeff m (d * g) = coeff m d * coeff 0 g := by
  rw [coeff_mul, Finset.sum_eq_single (m, 0)]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hi : i < m := by
      by_contra hc
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [hd i hi, zero_mul]
  · intro h; exact absurd (mem_antidiagonal.mpr (add_zero m)) h

theorem coeff_mul_of_vanish_right {f e : 𝔸⟦X⟧} {m : ℕ} (he : ∀ i < m, coeff i e = 0) :
    coeff m (f * e) = coeff 0 f * coeff m e := by
  rw [coeff_mul, Finset.sum_eq_single (0, m)]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hj : j < m := by
      by_contra hc
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [he j hj, mul_zero]
  · intro h; exact absurd (mem_antidiagonal.mpr (zero_add m)) h

theorem vanish_mul_left {f e : 𝔸⟦X⟧} {p : ℕ} (he : ∀ i < p, coeff i e = 0) :
    ∀ i < p, coeff i (f * e) = 0 := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [he x.2 (by omega), mul_zero]

namespace AgreeBelow
variable {p : ℕ} {f f' g g' h : 𝔸⟦X⟧}

theorem refl (p : ℕ) (f : 𝔸⟦X⟧) : AgreeBelow p f f := fun _ _ => rfl

theorem symm (hf : AgreeBelow p f g) : AgreeBelow p g f := fun m hm => (hf m hm).symm

theorem trans (hf : AgreeBelow p f g) (hg : AgreeBelow p g h) : AgreeBelow p f h :=
  fun m hm => (hf m hm).trans (hg m hm)

theorem mono {q : ℕ} (hf : AgreeBelow p f g) (hq : q ≤ p) : AgreeBelow q f g :=
  fun m hm => hf m (lt_of_lt_of_le hm hq)

theorem mul (hf : AgreeBelow p f f') (hg : AgreeBelow p g g') :
    AgreeBelow p (f * g) (f' * g') := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

theorem add (hf : AgreeBelow p f f') (hg : AgreeBelow p g g') :
    AgreeBelow p (f + g) (f' + g') := by
  intro m hm
  rw [map_add, map_add, hf m hm, hg m hm]

/-- The first coefficient where two agreeing products can differ. -/
theorem coeff_mul_sub (hm : 0 < p) (hf : AgreeBelow p f f') (hg : AgreeBelow p g g') :
    coeff p (f * g) - coeff p (f' * g') =
      (coeff p f - coeff p f') * coeff 0 g' + coeff 0 f' * (coeff p g - coeff p g') := by
  have hd : ∀ i < p, coeff i (f - f') = 0 := fun i hi => by rw [map_sub, hf i hi, sub_self]
  have he : ∀ i < p, coeff i (g - g') = 0 := fun i hi => by rw [map_sub, hg i hi, sub_self]
  have e : f * g = f' * g' + f' * (g - g') + (f - f') * g' + (f - f') * (g - g') := by noncomm_ring
  rw [e, map_add, map_add, map_add, coeff_mul_of_vanish_right he, coeff_mul_of_vanish_left hd,
    coeff_mul_of_vanish_left hd, he 0 hm, mul_zero, add_zero, map_sub, map_sub]
  abel

end AgreeBelow

theorem agreeBelow_succ {p : ℕ} {f g : 𝔸⟦X⟧} (h : AgreeBelow p f g) (hp : coeff p f = coeff p g) :
    AgreeBelow (p + 1) f g := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
  · exact h m hm
  · exact hp

theorem vanish_of_agreeBelow_one {p : ℕ} {f : 𝔸⟦X⟧} (h : AgreeBelow p f 1) :
    ∀ i, 0 < i → i < p → coeff i f = 0 := by
  intro i hi hip
  rw [h i hip, coeff_one, if_neg (by omega)]

/-! #### Commuting series -/

theorem commute_of_coeff {f g : 𝔸⟦X⟧} (h : ∀ i j, Commute (coeff i f) (coeff j g)) :
    Commute f g := by
  ext m
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun x _ => (h x.2 x.1).eq

theorem commute_C_of_coeff {A : 𝔸} {f : 𝔸⟦X⟧} (h : ∀ i, Commute A (coeff i f)) :
    Commute (PowerSeries.C A) f := by
  refine commute_of_coeff fun i j => ?_
  rw [coeff_C]
  split_ifs
  · exact h j
  · exact Commute.zero_left _

section Algebra
variable [Algebra ℂ 𝔸]

/-- Halves exist: `x + x = 0` forces `x = 0`. -/
theorem eq_zero_of_add_self {x : 𝔸} (h : x + x = 0) : x = 0 := by
  have : (2 : ℂ) • x = 0 := by rw [two_smul, h]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  calc x = (2 : ℂ)⁻¹ • ((2 : ℂ) • x) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = 0 := by rw [this, smul_zero]

/-- The series `∑ (A ^ j / j!) s ^ j` of `s ↦ exp (s A)`. -/
def expS (A : 𝔸) : 𝔸⟦X⟧ := mk fun j => ((j.factorial : ℂ)⁻¹) • A ^ j

@[simp] theorem coeff_expS (A : 𝔸) (j : ℕ) :
    coeff j (expS A) = ((j.factorial : ℂ)⁻¹) • A ^ j :=
  coeff_mk _ _

theorem coeff_zero_expS (A : 𝔸) : coeff 0 (expS A) = 1 := by simp

theorem coeff_one_expS (A : 𝔸) : coeff 1 (expS A) = A := by simp

theorem expS_zero : expS (0 : 𝔸) = 1 := by
  ext j
  rw [coeff_expS, coeff_one]
  rcases j with _ | j <;> simp

theorem inv_factorial_mul_choose {a b n : ℕ} (h : a + b = n) :
    ((n.factorial : ℂ)⁻¹) * (n.choose a : ℂ) = ((a.factorial : ℂ)⁻¹) * ((b.factorial : ℂ)⁻¹) := by
  subst h
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 : ((a + b).choose a : ℂ) * a.factorial * b.factorial = (a + b).factorial := by
    exact_mod_cast h1
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have hc : ((a + b).choose a : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  rw [← h2]
  field_simp

/-- The exponential series of commuting elements multiply. -/
theorem expS_mul_expS {A B : 𝔸} (h : Commute A B) : expS A * expS B = expS (A + B) := by
  ext n
  rw [coeff_mul, coeff_expS, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [coeff_expS, coeff_expS, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_factorial_mul_choose hx]

theorem expS_mul_expS_neg (A : 𝔸) : expS A * expS (-A) = 1 := by
  rw [expS_mul_expS (Commute.neg_right (Commute.refl A)), add_neg_cancel, expS_zero]

theorem expS_neg_mul_expS (A : 𝔸) : expS (-A) * expS A = 1 := by
  simpa using expS_mul_expS_neg (-A)

theorem commute_C_expS (A : 𝔸) : Commute (PowerSeries.C A) (expS A) :=
  commute_C_of_coeff fun i => by
    rw [coeff_expS]
    exact ((Commute.refl A).pow_right i).smul_right _

/-- The rescaling `s ↦ c s` of a power series. -/
def scaleS (c : ℂ) (f : 𝔸⟦X⟧) : 𝔸⟦X⟧ := mk fun m => c ^ m • coeff m f

@[simp] theorem coeff_scaleS (c : ℂ) (f : 𝔸⟦X⟧) (m : ℕ) :
    coeff m (scaleS c f) = c ^ m • coeff m f :=
  coeff_mk _ _

theorem scaleS_mul (c : ℂ) (f g : 𝔸⟦X⟧) : scaleS c (f * g) = scaleS c f * scaleS c g := by
  ext n
  simp only [coeff_scaleS, coeff_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [smul_mul_smul_comm, ← pow_add, hx]

theorem scaleS_one (c : ℂ) : scaleS c (1 : 𝔸⟦X⟧) = 1 := by
  ext n
  rw [coeff_scaleS, coeff_one]
  split_ifs with h
  · rw [h, pow_zero, one_smul]
  · rw [smul_zero]

theorem scaleS_expS (c : ℂ) (A : 𝔸) : scaleS c (expS A) = expS (c • A) := by
  ext n
  rw [coeff_scaleS, coeff_expS, coeff_expS, smul_pow, smul_comm]

theorem AgreeBelow.scaleS {p : ℕ} {f f' : 𝔸⟦X⟧} (c : ℂ) (hf : AgreeBelow p f f') :
    AgreeBelow p (scaleS c f) (scaleS c f') := by
  intro m hm
  rw [coeff_scaleS, coeff_scaleS, hf m hm]

/-- The product `∏_f exp (s A_f)` in list order, as a power series. -/
def prodS (l : List 𝔸) : 𝔸⟦X⟧ := (l.map expS).prod

@[simp] theorem prodS_nil : prodS ([] : List 𝔸) = 1 := rfl

theorem prodS_cons (A : 𝔸) (l : List 𝔸) : prodS (A :: l) = expS A * prodS l := by
  simp [prodS]

theorem prodS_append (l₁ l₂ : List 𝔸) : prodS (l₁ ++ l₂) = prodS l₁ * prodS l₂ := by
  simp [prodS, List.prod_append]

theorem prodS_singleton (A : 𝔸) : prodS [A] = expS A := by simp [prodS]

theorem scaleS_prodS (c : ℂ) (l : List 𝔸) : scaleS c (prodS l) = prodS (l.map (c • ·)) := by
  induction l with
  | nil => simp [scaleS_one]
  | cons A l ih => rw [prodS_cons, scaleS_mul, ih, scaleS_expS, List.map_cons, prodS_cons]

/-- The inverse product, `∏ exp (-s A_f)` in reversed order. -/
def invS (l : List 𝔸) : 𝔸⟦X⟧ := prodS (l.reverse.map Neg.neg)

@[simp] theorem invS_nil : invS ([] : List 𝔸) = 1 := rfl

theorem invS_cons (A : 𝔸) (l : List 𝔸) : invS (A :: l) = invS l * expS (-A) := by
  simp [invS, prodS_append, prodS_singleton]

theorem prodS_mul_invS (l : List 𝔸) : prodS l * invS l = 1 := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [prodS_cons, invS_cons, mul_assoc, ← mul_assoc (prodS l), ih, one_mul, expS_mul_expS_neg]

theorem invS_mul_prodS (l : List 𝔸) : invS l * prodS l = 1 := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [prodS_cons, invS_cons, mul_assoc, ← mul_assoc (expS (-A)), expS_neg_mul_expS, one_mul, ih]

/-- A palindromic product formula `S` satisfies `S(s) S(-s) = 1`. -/
theorem prodS_mul_scaleS_neg_one {l : List 𝔸} (hl : l.reverse = l) :
    prodS l * scaleS (-1) (prodS l) = 1 := by
  rw [scaleS_prodS]
  have e : l.map ((-1 : ℂ) • ·) = l.reverse.map Neg.neg := by
    rw [hl]
    exact List.map_congr_left fun A _ => neg_one_smul ℂ A
  rw [e]
  exact prodS_mul_invS l

theorem coeff_zero_prodS (l : List 𝔸) : coeff 0 (prodS l) = 1 := by
  induction l with
  | nil => simp
  | cons A l ih => rw [prodS_cons, coeff_zero_mul', coeff_zero_expS, ih, one_mul]

theorem coeff_one_prodS (l : List 𝔸) : coeff 1 (prodS l) = l.sum := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [prodS_cons, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      sum_singleton]
    simp [coeff_expS, ih, coeff_zero_prodS, List.sum_cons, add_comm]

/-! #### Order conditions -/

/-- A palindromic series that agrees with a palindromic exponential below an even degree `m`
agrees with it in degree `m` too: the first deviation `F` would give `2 F = 0`. -/
theorem agreeBelow_succ_of_even {P E : 𝔸⟦X⟧} {m : ℕ} (hm : Even m) (hm0 : 0 < m)
    (hP : P * scaleS (-1) P = 1) (hE : E * scaleS (-1) E = 1) (h0 : coeff 0 E = 1)
    (h : AgreeBelow m P E) : AgreeBelow (m + 1) P E := by
  have key := AgreeBelow.coeff_mul_sub hm0 h (h.scaleS (-1))
  rw [hP, hE, sub_self, coeff_scaleS, coeff_scaleS, coeff_scaleS, hm.neg_one_pow, one_smul,
    one_smul, pow_zero, one_smul, h0, mul_one, one_mul] at key
  exact agreeBelow_succ h (sub_eq_zero.mp (eq_zero_of_add_self key.symm))

/-- The triple jump `P(cs) P(ds) P(cs)` with `2 c^m + d^m = 0` removes the first deviation of
degree `m`. -/
theorem agreeBelow_succ_triple {P E : 𝔸⟦X⟧} {m : ℕ} (hm0 : 0 < m) (h0 : coeff 0 E = 1)
    (h : AgreeBelow m P E) {c d : ℂ} (hcd : 2 * c ^ m + d ^ m = 0) :
    AgreeBelow (m + 1) (scaleS c P * scaleS d P * scaleS c P)
      (scaleS c E * scaleS d E * scaleS c E) := by
  have hc := h.scaleS c
  have hd := h.scaleS d
  have h1 := AgreeBelow.coeff_mul_sub hm0 hc hd
  have h2 := AgreeBelow.coeff_mul_sub hm0 (hc.mul hd) hc
  refine agreeBelow_succ ((hc.mul hd).mul hc) (sub_eq_zero.mp ?_)
  rw [h2, h1]
  simp only [coeff_zero_mul', coeff_scaleS, pow_zero, one_smul, h0, mul_one, one_mul, ← smul_sub]
  rw [← add_smul, ← add_smul]
  have : c ^ m + d ^ m + c ^ m = 0 := by linear_combination hcd
  rw [this, zero_smul]

end Algebra
end Formal

end ProductFormula
end GibbsDepth
