import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Algebra.BigOperators.Field

/-!
# Suzuki's product formulas

Product formulas of arbitrary even order, and the variation of constants for their rest. The order
conditions are proved for formal power series over a noncommutative ring, without the
Baker-Campbell-Hausdorff formula.

* `suzuki Λ k`: the stages of Suzuki's formula of order `2 k + 2` for `Λ` colours. A stage is a colour
  with a real coefficient. The stages do not depend on the operators.
* `ProductFormula.agreeBelow_suzuki`: the product of the exponentials of the stages agrees with the
  exponential of the sum up to the order `2 k + 2`. The proof is by the triple jump
  (`agreeBelow_succ_triple`) and by the symmetry of palindromes (`agreeBelow_succ_of_even`).
* `ProductFormula.coeff_gen_eq_zero`: the generator of the rest has no coefficients below this order.
* `ProductFormula.Maj`, `ProductFormula.evalS`: majorants by exponential series, and values of power
  series in a Banach algebra.
* `ProductFormula.hasDerivAt_rest`: the rest `W(s) = P(s)⁻¹ exp (s Q)` of a product of exponentials `P(s)`
  solves `W' = R(s) W`, where `R` is the value of the power series `P⁻¹ Q P - P⁻¹ P'`.
-/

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

/-! #### Conjugation by exponential series -/

theorem C_smul' (z : ℂ) (A : 𝔸) : PowerSeries.C (z • A) = z • PowerSeries.C A := by
  ext m
  rw [coeff_smul, coeff_C, coeff_C, smul_ite, smul_zero]

theorem commute_expS {R : 𝔸} {F : 𝔸⟦X⟧} (h : ∀ m, Commute R (coeff m F)) : Commute (expS R) F :=
  commute_of_coeff fun i j => by
    rw [coeff_expS]
    exact ((h j).pow_left i).smul_left _

/-- A part `R` of the exponent that commutes with everything else drops out of a conjugation. -/
theorem expS_conj_add {R L : 𝔸} {F : 𝔸⟦X⟧} (hL : Commute R L) (hF : ∀ m, Commute R (coeff m F)) :
    expS (-(R + L)) * F * expS (R + L) = expS (-L) * F * expS L := by
  have h1 : expS (-(R + L)) = expS (-L) * expS (-R) := by
    rw [expS_mul_expS (hL.symm.neg_left.neg_right), neg_add_rev]
  rw [h1, ← expS_mul_expS hL]
  calc expS (-L) * expS (-R) * F * (expS R * expS L)
      = expS (-L) * (expS (-R) * (F * expS R)) * expS L := by simp only [mul_assoc]
    _ = _ := by
      rw [← (commute_expS hF).eq, ← mul_assoc (expS (-R)), expS_neg_mul_expS, one_mul]

/-! #### The formal derivative and the generator of the rest -/

/-- The formal derivative. -/
def derivS (f : 𝔸⟦X⟧) : 𝔸⟦X⟧ := mk fun m => (m + 1) • coeff (m + 1) f

omit [Algebra ℂ 𝔸] in
theorem coeff_derivS (f : 𝔸⟦X⟧) (m : ℕ) : coeff m (derivS f) = (m + 1) • coeff (m + 1) f := coeff_mk _ _

omit [Algebra ℂ 𝔸] in
theorem derivS_mul (f g : 𝔸⟦X⟧) : derivS (f * g) = derivS f * g + f * derivS g := by
  ext m
  rw [coeff_derivS, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.smul_sum]
  have h : ∀ x ∈ antidiagonal (m + 1), (m + 1) • (coeff x.1 f * coeff x.2 g) =
      x.1 • (coeff x.1 f * coeff x.2 g) + x.2 • (coeff x.1 f * coeff x.2 g) := fun x hx => by
    rw [← add_smul, mem_antidiagonal.mp hx]
  rw [sum_congr rfl h, sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ' (f := fun x => x.2 • (coeff x.1 f * coeff x.2 g)), zero_smul, zero_smul,
    zero_add, zero_add]
  refine congrArg₂ _ (sum_congr rfl fun x _ => ?_) (sum_congr rfl fun x _ => ?_)
  · rw [coeff_derivS, smul_mul_assoc]
  · rw [coeff_derivS, mul_smul_comm]

omit [Algebra ℂ 𝔸] in
theorem coeff_C_mul' (A : 𝔸) (f : 𝔸⟦X⟧) (m : ℕ) : coeff m (PowerSeries.C A * f) = A * coeff m f := by
  rw [PowerSeries.coeff_C_mul]

theorem derivS_expS (A : 𝔸) : derivS (expS A) = PowerSeries.C A * expS A := by
  ext m
  rw [coeff_derivS, coeff_C_mul', coeff_expS, coeff_expS, pow_succ', mul_smul_comm,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ]
  congr 1
  have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  push_cast
  field_simp

/-- The logarithmic derivative `P⁻¹ P'` of the product `P = ∏_f exp (s A_f)`. It is the sum of
`Q_f⁻¹ A_f Q_f`, where `Q_f` is the product of the factors after `f`. -/
def genS : List 𝔸 → 𝔸⟦X⟧
  | [] => 0
  | A :: l => invS l * PowerSeries.C A * prodS l + genS l

theorem derivS_prodS (l : List 𝔸) : derivS (prodS l) = prodS l * genS l := by
  induction l with
  | nil =>
    ext m
    rw [coeff_derivS, prodS_nil, genS, mul_zero, coeff_one, if_neg m.succ_ne_zero, smul_zero, map_zero]
  | cons A l ih =>
    rw [prodS_cons, derivS_mul, ih, derivS_expS, (commute_C_expS A).eq, genS, mul_add]
    congr 1
    · simp only [mul_assoc]
      rw [← mul_assoc (prodS l) (invS l), prodS_mul_invS, one_mul]
    · rw [mul_assoc]

/-- **The order of the residual generator.** If `P` agrees with `exp (s Q)` up to the order `p`, then the
generator `P⁻¹ Q P - P⁻¹ P'` of the rest `P⁻¹ exp (s Q)` has no coefficients below the order `p`. -/
theorem coeff_gen_eq_zero {l : List 𝔸} {Q : 𝔸} {p : ℕ} (h : AgreeBelow (p + 1) (prodS l) (expS Q)) :
    ∀ m < p, coeff m (invS l * PowerSeries.C Q * prodS l - genS l) = 0 := by
  have h1 : prodS l * (invS l * PowerSeries.C Q * prodS l - genS l) =
      PowerSeries.C Q * prodS l - derivS (prodS l) := by
    rw [mul_sub, derivS_prodS, ← mul_assoc, ← mul_assoc, prodS_mul_invS, one_mul]
  have h2 : ∀ m < p, coeff m (prodS l * (invS l * PowerSeries.C Q * prodS l - genS l)) = 0 := fun m hm => by
    rw [h1, map_sub, coeff_derivS, h (m + 1) (by omega), ← coeff_derivS, derivS_expS, coeff_C_mul',
      coeff_C_mul', h m (by omega), sub_self]
  intro m hm
  have h3 := vanish_mul_left (f := invS l) h2 m hm
  rwa [← mul_assoc, invS_mul_prodS, one_mul] at h3

end Algebra
end Formal

end ProductFormula

/-! ### Suzuki's formulas -/

/-- The stages of a product formula: a colour and a real coefficient. -/
abbrev Stages (Λ : ℕ) := List (Fin Λ × ℝ)

namespace Stages
variable {Λ : ℕ}

/-- Rescaled stages. -/
def scale (c : ℝ) (l : Stages Λ) : Stages Λ := l.map fun f => (f.1, c * f.2)

/-- The sum of the absolute coefficients. -/
def total (l : Stages Λ) : ℝ := (l.map fun f => |f.2|).sum

/-- The sum of the coefficients of one colour. -/
def weight (l : Stages Λ) (γ : Fin Λ) : ℝ := (l.map fun f => if f.1 = γ then f.2 else 0).sum

/-- The generators of the stages, for one element of a ring for every colour. -/
def gens {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (B : Fin Λ → 𝔸) (l : Stages Λ) : List 𝔸 :=
  l.map fun f => (f.2 : ℂ) • B f.1

@[simp] theorem total_nil : total ([] : Stages Λ) = 0 := rfl

@[simp] theorem total_cons (f : Fin Λ × ℝ) (l : Stages Λ) : total (f :: l) = |f.2| + total l := by
  simp [total]

theorem total_append (l₁ l₂ : Stages Λ) : total (l₁ ++ l₂) = total l₁ + total l₂ := by
  simp [total]

theorem total_nonneg (l : Stages Λ) : 0 ≤ total l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _

theorem total_scale (c : ℝ) (l : Stages Λ) : total (l.scale c) = |c| * total l := by
  rw [total, scale, List.map_map, total, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun f _ => abs_mul c f.2)

@[simp] theorem weight_nil (γ : Fin Λ) : weight ([] : Stages Λ) γ = 0 := rfl

@[simp] theorem weight_cons (f : Fin Λ × ℝ) (l : Stages Λ) (γ : Fin Λ) :
    weight (f :: l) γ = (if f.1 = γ then f.2 else 0) + weight l γ := by
  simp [weight]

theorem weight_append (l₁ l₂ : Stages Λ) (γ : Fin Λ) :
    weight (l₁ ++ l₂) γ = weight l₁ γ + weight l₂ γ := by
  simp [weight]

theorem weight_reverse (l : Stages Λ) (γ : Fin Λ) : weight l.reverse γ = weight l γ := by
  simp [weight, List.sum_reverse]

theorem weight_scale (c : ℝ) (l : Stages Λ) (γ : Fin Λ) : weight (l.scale c) γ = c * weight l γ := by
  rw [weight, scale, List.map_map, weight, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
  change (if f.1 = γ then c * f.2 else 0) = _
  split_ifs <;> simp

theorem length_scale (c : ℝ) (l : Stages Λ) : (l.scale c).length = l.length := List.length_map _

section Gens
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (B : Fin Λ → 𝔸)

@[simp] theorem gens_nil : gens B [] = [] := rfl

@[simp] theorem gens_cons (f : Fin Λ × ℝ) (l : Stages Λ) :
    gens B (f :: l) = ((f.2 : ℂ) • B f.1) :: gens B l := rfl

theorem gens_append (l₁ l₂ : Stages Λ) : gens B (l₁ ++ l₂) = gens B l₁ ++ gens B l₂ := List.map_append

theorem gens_reverse (l : Stages Λ) : gens B l.reverse = (gens B l).reverse := List.map_reverse

theorem gens_scale (c : ℝ) (l : Stages Λ) : gens B (l.scale c) = (gens B l).map ((c : ℂ) • ·) := by
  rw [gens, scale, gens, List.map_map, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_def, Complex.ofReal_mul, smul_smul]

end Gens
end Stages

/-- Strang's formula: every colour with the coefficient `1 / 2`, forward and backward. -/
def strang (Λ : ℕ) : Stages Λ :=
  (List.finRange Λ).map (fun γ => (γ, (1 / 2 : ℝ))) ++
    ((List.finRange Λ).map (fun γ => (γ, (1 / 2 : ℝ)))).reverse

/-- The coefficient of the triple jump from the order `2 k + 2` to the order `2 k + 4`. -/
def jump (k : ℕ) : ℝ := (2 - (2 : ℝ) ^ ((1 : ℝ) / (2 * k + 3)))⁻¹

/-- **Suzuki's product formula** of order `2 k + 2` for `Λ` colours. The stages depend only on `Λ` and `k`. -/
def suzuki (Λ : ℕ) : ℕ → Stages Λ
  | 0 => strang Λ
  | k + 1 => (suzuki Λ k).scale (jump k) ++ (suzuki Λ k).scale (1 - 2 * jump k) ++
      (suzuki Λ k).scale (jump k)

namespace ProductFormula
variable {Λ : ℕ}

theorem length_suzuki (Λ k : ℕ) : (suzuki Λ k).length = 2 * Λ * 3 ^ k := by
  induction k with
  | zero => simp [suzuki, strang]; ring
  | succ k ih =>
    rw [suzuki, List.length_append, List.length_append, Stages.length_scale, Stages.length_scale, ih]
    ring

/-- The formula is a palindrome. -/
theorem reverse_suzuki (Λ k : ℕ) : (suzuki Λ k).reverse = suzuki Λ k := by
  induction k with
  | zero => rw [suzuki, strang, List.reverse_append, List.reverse_reverse]
  | succ k ih =>
    have h (c : ℝ) : ((suzuki Λ k).scale c).reverse = (suzuki Λ k).scale c := by
      rw [Stages.scale, ← List.map_reverse, ih]
    rw [suzuki, List.reverse_append, List.reverse_append, h, h, List.append_assoc]

/-- The coefficients of every colour have the sum one. -/
theorem weight_suzuki (Λ k : ℕ) (γ : Fin Λ) : (suzuki Λ k).weight γ = 1 := by
  induction k with
  | zero =>
    have h : Stages.weight ((List.finRange Λ).map fun γ => (γ, (1 / 2 : ℝ))) γ = 1 / 2 := by
      rw [Stages.weight, List.map_map, ← Fin.sum_univ_def]
      simp
    rw [suzuki, strang, Stages.weight_append, Stages.weight_reverse, h]
    norm_num
  | succ k ih =>
    rw [suzuki, Stages.weight_append, Stages.weight_append, Stages.weight_scale, Stages.weight_scale, ih]
    ring

/-- The equation for the coefficients of the triple jump. -/
theorem jump_spec (k : ℕ) : 2 * jump k ^ (2 * k + 3) + (1 - 2 * jump k) ^ (2 * k + 3) = 0 := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * k + 3)) with hr
  have hk : (0 : ℝ) < 2 * k + 3 := by positivity
  have h1 : r ^ (2 * k + 3) = 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    push_cast
    rw [one_div_mul_cancel hk.ne', Real.rpow_one]
  have h2 : r < 2 := by
    calc r < (2 : ℝ) ^ (1 : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
          rw [div_lt_one hk]
          have : (0 : ℝ) ≤ k := k.cast_nonneg
          linarith
      _ = 2 := Real.rpow_one 2
  have h3 : 2 - r ≠ 0 := by linarith
  have h4 : 1 - 2 * jump k = -(r * jump k) := by
    rw [jump, ← hr]
    field_simp
    ring
  rw [h4, Odd.neg_pow ⟨k + 1, by ring⟩, mul_pow, h1]
  ring

section Order
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (B : Fin Λ → 𝔸)

theorem reverse_gens_suzuki (k : ℕ) : ((suzuki Λ k).gens B).reverse = (suzuki Λ k).gens B := by
  rw [← Stages.gens_reverse, reverse_suzuki]

/-- **The order of Suzuki's formula.** The series of the product and of the exponential of the sum have the
same coefficients up to the order `2 k + 2`. -/
theorem agreeBelow_suzuki (k : ℕ) :
    AgreeBelow (2 * k + 3) (prodS ((suzuki Λ k).gens B)) (expS (∑ γ, B γ)) := by
  have hE : expS (∑ γ, B γ) * scaleS (-1) (expS (∑ γ, B γ)) = 1 := by
    rw [scaleS_expS, neg_one_smul, expS_mul_expS_neg]
  have h0 : coeff 0 (expS (∑ γ, B γ)) = 1 := coeff_zero_expS _
  induction k with
  | zero =>
    refine agreeBelow_succ_of_even (m := 2) even_two two_pos
      (prodS_mul_scaleS_neg_one (reverse_gens_suzuki B 0)) hE h0 ?_
    refine agreeBelow_succ (agreeBelow_succ (fun m hm => absurd hm m.not_lt_zero) ?_) ?_
    · rw [coeff_zero_prodS, h0]
    · have h : (Stages.gens B ((List.finRange Λ).map fun γ => (γ, (1 / 2 : ℝ)))).sum =
          (1 / 2 : ℂ) • ∑ γ, B γ := by
        rw [Stages.gens, List.map_map, ← Fin.sum_univ_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        change (((1 / 2 : ℝ) : ℂ)) • B γ = (1 / 2 : ℂ) • B γ
        rw [show (((1 / 2 : ℝ) : ℂ)) = 1 / 2 by norm_num]
      rw [coeff_one_prodS, coeff_one_expS, suzuki, strang, Stages.gens_append, Stages.gens_reverse,
        List.sum_append, List.sum_reverse, h, ← add_smul]
      norm_num
  | succ k ih =>
    have hc : (2 : ℂ) * (jump k : ℂ) ^ (2 * k + 3) + ((1 - 2 * jump k : ℝ) : ℂ) ^ (2 * k + 3) = 0 := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (jump_spec k)
    have h1 := agreeBelow_succ_triple (by omega) h0 ih hc
    have h2 : scaleS (jump k : ℂ) (expS (∑ γ, B γ)) * scaleS ((1 - 2 * jump k : ℝ) : ℂ) (expS (∑ γ, B γ)) *
        scaleS (jump k : ℂ) (expS (∑ γ, B γ)) = expS (∑ γ, B γ) := by
      have h (c d : ℂ) : Commute (c • ∑ γ, B γ) (d • ∑ γ, B γ) :=
        ((Commute.refl _).smul_left c).smul_right d
      rw [scaleS_expS, scaleS_expS, expS_mul_expS (h _ _), ← add_smul, expS_mul_expS (h _ _), ← add_smul]
      congr 1
      rw [show (jump k : ℂ) + ((1 - 2 * jump k : ℝ) : ℂ) + (jump k : ℂ) = 1 by push_cast; ring, one_smul]
    have h3 : prodS ((suzuki Λ (k + 1)).gens B) = scaleS (jump k : ℂ) (prodS ((suzuki Λ k).gens B)) *
        scaleS ((1 - 2 * jump k : ℝ) : ℂ) (prodS ((suzuki Λ k).gens B)) *
          scaleS (jump k : ℂ) (prodS ((suzuki Λ k).gens B)) := by
      rw [suzuki, Stages.gens_append, Stages.gens_append, prodS_append, prodS_append, scaleS_prodS,
        scaleS_prodS, Stages.gens_scale, Stages.gens_scale]
    rw [h2, ← h3] at h1
    have h4 := agreeBelow_succ_of_even (m := 2 * k + 4) ⟨k + 2, by ring⟩ (by omega)
      (prodS_mul_scaleS_neg_one (reverse_gens_suzuki B (k + 1))) hE h0 h1
    exact h4

end Order

/-! ### Convergent power series in a Banach algebra -/

section Majorants
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The coefficients of `f` are bounded by those of `c exp (M s)`. -/
def Maj (c M : ℝ) (f : 𝔸⟦X⟧) : Prop := ∀ m, ‖coeff m f‖ ≤ c * (M ^ m / m.factorial)

namespace Maj
variable {c d M N : ℝ} {f g : 𝔸⟦X⟧} {A : 𝔸}

omit [NormedAlgebra ℂ 𝔸] in
theorem nonneg (hf : Maj c M f) : 0 ≤ c := by simpa using (norm_nonneg _).trans (hf 0)

omit [NormedAlgebra ℂ 𝔸] in
theorem mono (hf : Maj c M f) (hM : 0 ≤ M) (hc : c ≤ d) (hMN : M ≤ N) : Maj d N f := fun m =>
  (hf m).trans (mul_le_mul hc (by gcongr) (by positivity) (hf.nonneg.trans hc))

omit [NormedAlgebra ℂ 𝔸] in
theorem add (hf : Maj c M f) (hg : Maj d M g) : Maj (c + d) M (f + g) := fun m => by
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf m) (hg m))

omit [NormedAlgebra ℂ 𝔸] in
theorem sub (hf : Maj c M f) (hg : Maj d M g) : Maj (c + d) M (f - g) := fun m => by
  rw [map_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf m) (hg m))

omit [NormedAlgebra ℂ 𝔸] in
theorem zero (M : ℝ) : Maj 0 M (0 : 𝔸⟦X⟧) := fun m => by simp

theorem smul (hf : Maj c M f) (z : ℂ) : Maj (‖z‖ * c) M (z • f) := fun m => by
  rw [coeff_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf m) (norm_nonneg z)

omit [NormedAlgebra ℂ 𝔸] in
/-- **Products of majorants.** The rates add. -/
theorem mul (hf : Maj c M f) (hg : Maj d N g) : Maj (c * d) (M + N) (f * g) := fun m => by
  rw [coeff_mul, (Commute.all M N).add_pow', Finset.sum_div, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x hx => ?_
  rw [mem_antidiagonal] at hx
  refine (norm_mul_le _ _).trans ((mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hf x.1))).trans_eq ?_)
  subst hx
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x.1 x.2)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 : ((x.1 + x.2).choose x.1 : ℝ) * x.1.factorial * x.2.factorial = (x.1 + x.2).factorial := by
    exact_mod_cast h1
  have ha : (x.1.factorial : ℝ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
  have hb : (x.2.factorial : ℝ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
  have hc : ((x.1 + x.2).choose x.1 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right x.1 x.2)).ne'
  rw [← h2, nsmul_eq_mul]
  field_simp

omit [NormedAlgebra ℂ 𝔸] in
theorem const (A : 𝔸) (hM : 0 ≤ M) : Maj ‖A‖ M (PowerSeries.C A) := fun m => by
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · rw [norm_zero]; positivity

theorem expS (h1 : ‖(1 : 𝔸)‖ ≤ c) (hc : 1 ≤ c) (hA : ‖A‖ ≤ M) : Maj c M (expS A) := fun m => by
  rw [coeff_expS, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, ← mul_assoc, mul_comm c,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases m with _ | m
  · simpa using h1
  · refine (norm_pow_le' A m.succ_pos).trans ((pow_le_pow_left₀ (norm_nonneg A) hA _).trans ?_)
    exact le_mul_of_one_le_left (pow_nonneg ((norm_nonneg A).trans hA) _) hc

theorem summable (hf : Maj c M f) (s : ℂ) : Summable fun m => ‖s ^ m • coeff m f‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((Real.summable_pow_div_factorial (‖s‖ * M)).mul_left c)
  rw [norm_smul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (hf m) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end Maj

/-- The power series converges everywhere. -/
def Entire (f : 𝔸⟦X⟧) : Prop := ∃ c M : ℝ, 0 ≤ M ∧ Maj c M f

/-- The value of a power series at `s`. -/
def evalS (f : 𝔸⟦X⟧) (s : ℂ) : 𝔸 := ∑' m, s ^ m • coeff m f

namespace Entire
variable {f g : 𝔸⟦X⟧}

theorem summable (hf : Entire f) (s : ℂ) : Summable fun m => ‖s ^ m • coeff m f‖ := by
  obtain ⟨c, M, -, h⟩ := hf
  exact h.summable s

omit [NormedAlgebra ℂ 𝔸] in
theorem mul (hf : Entire f) (hg : Entire g) : Entire (f * g) := by
  obtain ⟨c, M, hM, h⟩ := hf
  obtain ⟨d, N, hN, h'⟩ := hg
  exact ⟨_, _, add_nonneg hM hN, h.mul h'⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem add (hf : Entire f) (hg : Entire g) : Entire (f + g) := by
  obtain ⟨c, M, hM, h⟩ := hf
  obtain ⟨d, N, hN, h'⟩ := hg
  exact ⟨_, _, hM.trans (le_max_left M N), (h.mono hM le_rfl (le_max_left M N)).add
    (h'.mono hN le_rfl (le_max_right M N))⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem sub (hf : Entire f) (hg : Entire g) : Entire (f - g) := by
  obtain ⟨c, M, hM, h⟩ := hf
  obtain ⟨d, N, hN, h'⟩ := hg
  exact ⟨_, _, hM.trans (le_max_left M N), (h.mono hM le_rfl (le_max_left M N)).sub
    (h'.mono hN le_rfl (le_max_right M N))⟩

theorem smul (hf : Entire f) (z : ℂ) : Entire (z • f) := by
  obtain ⟨c, M, hM, h⟩ := hf
  exact ⟨_, _, hM, h.smul z⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem zero : Entire (0 : 𝔸⟦X⟧) := ⟨0, 0, le_rfl, Maj.zero 0⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem const (A : 𝔸) : Entire (PowerSeries.C A) := ⟨_, 0, le_rfl, Maj.const A le_rfl⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem one : Entire (1 : 𝔸⟦X⟧) := by simpa using const (1 : 𝔸)

theorem expS (A : 𝔸) : Entire (expS A) :=
  ⟨max ‖(1 : 𝔸)‖ 1, ‖A‖, norm_nonneg A, Maj.expS (le_max_left _ _) (le_max_right _ _) le_rfl⟩

omit [NormedAlgebra ℂ 𝔸] in
theorem sum {ι : Type*} (s : Finset ι) {F : ι → 𝔸⟦X⟧} (h : ∀ i ∈ s, Entire (F i)) :
    Entire (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prodS (l : List 𝔸) : Entire (prodS l) := by
  induction l with
  | nil => exact one
  | cons A l ih => rw [prodS_cons]; exact (expS A).mul ih

theorem invS (l : List 𝔸) : Entire (invS l) := prodS _

theorem genS (l : List 𝔸) : Entire (genS l) := by
  induction l with
  | nil => exact zero
  | cons A l ih => exact (((invS l).mul (const A)).mul (prodS l)).add ih

end Entire

section Eval
variable {f g : 𝔸⟦X⟧} (s : ℂ)

theorem evalS_add [CompleteSpace 𝔸] (hf : Entire f) (hg : Entire g) :
    evalS (f + g) s = evalS f s + evalS g s := by
  rw [evalS, evalS, evalS, ← (hf.summable s).of_norm.tsum_add (hg.summable s).of_norm]
  exact tsum_congr fun m => by rw [map_add, smul_add]

theorem evalS_sub [CompleteSpace 𝔸] (hf : Entire f) (hg : Entire g) :
    evalS (f - g) s = evalS f s - evalS g s := by
  rw [evalS, evalS, evalS, ← (hf.summable s).of_norm.tsum_sub (hg.summable s).of_norm]
  exact tsum_congr fun m => by rw [map_sub, smul_sub]

theorem evalS_smul (z : ℂ) (f : 𝔸⟦X⟧) : evalS (z • f) s = z • evalS f s := by
  rw [evalS, evalS, ← tsum_const_smul'']
  exact tsum_congr fun m => by rw [coeff_smul, smul_comm]

theorem evalS_sum [CompleteSpace 𝔸] {ι : Type*} (t : Finset ι) {F : ι → 𝔸⟦X⟧} (h : ∀ i ∈ t, Entire (F i)) :
    evalS (∑ i ∈ t, F i) s = ∑ i ∈ t, evalS (F i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [evalS]
  | insert a t ha ih =>
    have h' : ∀ i ∈ t, Entire (F i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, evalS_add s (h a (mem_insert_self a t)) (.sum t h'), ih h']

theorem evalS_zero : evalS (0 : 𝔸⟦X⟧) s = 0 := by simp [evalS]

theorem evalS_C (A : 𝔸) : evalS (PowerSeries.C A) s = A := by
  rw [evalS, tsum_eq_single 0 fun m hm => by rw [coeff_C, if_neg hm, smul_zero]]
  simp

theorem evalS_one : evalS (1 : 𝔸⟦X⟧) s = 1 := by simpa using evalS_C s (1 : 𝔸)

/-- The value is multiplicative. -/
theorem evalS_mul [CompleteSpace 𝔸] (hf : Entire f) (hg : Entire g) :
    evalS (f * g) s = evalS f s * evalS g s := by
  rw [evalS, evalS, evalS,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable s) (hg.summable s)]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Finset.smul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [smul_mul_smul_comm, ← pow_add, hx]

theorem continuous_evalS [CompleteSpace 𝔸] (hf : Entire f) : Continuous (evalS f) := by
  obtain ⟨c, M, hM, h⟩ := hf
  have h0 (m : ℕ) : Continuous fun s : ℂ => s ^ m • coeff m f := (continuous_pow m).smul continuous_const
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  have hu : Summable fun m : ℕ => c * (((‖s₀‖ + 1) * M) ^ m / m.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left c
  have h1 : ContinuousOn (evalS f) (Metric.ball 0 (‖s₀‖ + 1)) :=
    continuousOn_tsum (fun m => (h0 m).continuousOn) hu fun m s hs => by
      have h2 : ‖s‖ ≤ ‖s₀‖ + 1 := (mem_ball_zero_iff.mp hs).le
      rw [norm_smul, norm_pow]
      calc ‖s‖ ^ m * ‖coeff m f‖ ≤ (‖s₀‖ + 1) ^ m * (c * (M ^ m / m.factorial)) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg s) h2 m) (h m) (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  exact h1.continuousAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)))

theorem evalS_expS (A : 𝔸) : evalS (expS A) s = NormedSpace.exp (s • A) := by
  rw [evalS, NormedSpace.exp_eq_tsum ℂ]
  exact tsum_congr fun m => by rw [coeff_expS, smul_pow, smul_comm]

theorem evalS_prodS [CompleteSpace 𝔸] (l : List 𝔸) :
    evalS (prodS l) s = (l.map fun A => NormedSpace.exp (s • A)).prod := by
  induction l with
  | nil => exact evalS_one s
  | cons A l ih =>
    rw [prodS_cons, evalS_mul s (.expS A) (.prodS l), ih, evalS_expS, List.map_cons, List.prod_cons]

theorem evalS_prodS_mul_invS [CompleteSpace 𝔸] (l : List 𝔸) : evalS (prodS l) s * evalS (invS l) s = 1 := by
  rw [← evalS_mul s (.prodS l) (.invS l), prodS_mul_invS, evalS_one]

theorem evalS_invS_mul_prodS [CompleteSpace 𝔸] (l : List 𝔸) : evalS (invS l) s * evalS (prodS l) s = 1 := by
  rw [← evalS_mul s (.invS l) (.prodS l), invS_mul_prodS, evalS_one]

end Eval

/-! ### Variation of constants -/

section Rest
variable [CompleteSpace 𝔸]

theorem hasDerivAt_exp_real (A : 𝔸) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • A)) (A * NormedSpace.exp ((s : ℂ) • A)) s := by
  letI := IsScalarTower.restrictScalars ℝ ℂ 𝔸
  have h := (hasDerivAt_exp_smul_const' A (s : ℂ)).scomp s Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using h

theorem hasDerivAt_invS (l : List 𝔸) (s : ℝ) :
    HasDerivAt (fun t : ℝ => evalS (invS l) t) (-(evalS (genS l) s * evalS (invS l) s)) s := by
  induction l with
  | nil =>
    have h : (fun t : ℝ => evalS (invS ([] : List 𝔸)) t) = fun _ => 1 := funext fun t => evalS_one _
    rw [h, genS, evalS_zero, zero_mul, neg_zero]
    exact hasDerivAt_const s 1
  | cons A l ih =>
    have h : (fun t : ℝ => evalS (invS (A :: l)) t) =
        fun t : ℝ => evalS (invS l) t * NormedSpace.exp ((t : ℂ) • -A) := funext fun t => by
      rw [invS_cons, evalS_mul _ (.invS l) (.expS _), evalS_expS]
    have e := evalS_prodS_mul_invS (s : ℂ) l
    rw [h]
    refine (ih.mul (hasDerivAt_exp_real (-A) s)).congr_deriv ?_
    rw [congrFun h s, genS, evalS_add _ (((Entire.invS l).mul (.const A)).mul (.prodS l)) (.genS l),
      evalS_mul _ ((Entire.invS l).mul (.const A)) (.prodS l), evalS_mul _ (.invS l) (.const A), evalS_C]
    set V := evalS (invS l) (s : ℂ)
    set P := evalS (prodS l) (s : ℂ)
    set D := evalS (genS l) (s : ℂ)
    set E := NormedSpace.exp ((s : ℂ) • -A)
    have e2 : (V * A * P + D) * (V * E) = V * A * E + D * V * E := by
      calc (V * A * P + D) * (V * E) = V * A * (P * V) * E + D * V * E := by noncomm_ring
        _ = _ := by rw [e, mul_one]
    rw [e2]
    noncomm_ring

/-- **Variation of constants.** The rest `W(s) = P(s)⁻¹ exp (s Q)` of a product `P(s) = ∏_f exp (s A_f)`
solves `W' = R(s) W` with `R = P⁻¹ Q P - P⁻¹ P'`. -/
theorem hasDerivAt_rest (l : List 𝔸) (Q : 𝔸) (s : ℝ) :
    HasDerivAt (fun t : ℝ => evalS (invS l) t * NormedSpace.exp ((t : ℂ) • Q))
      (evalS (invS l * PowerSeries.C Q * prodS l - genS l) s *
        (evalS (invS l) s * NormedSpace.exp ((s : ℂ) • Q))) s := by
  refine ((hasDerivAt_invS l s).mul (hasDerivAt_exp_real Q s)).congr_deriv ?_
  have e := evalS_prodS_mul_invS (s : ℂ) l
  rw [evalS_sub _ (((Entire.invS l).mul (.const Q)).mul (.prodS l)) (.genS l),
    evalS_mul _ ((Entire.invS l).mul (.const Q)) (.prodS l), evalS_mul _ (.invS l) (.const Q), evalS_C]
  set V := evalS (invS l) (s : ℂ)
  set P := evalS (prodS l) (s : ℂ)
  set D := evalS (genS l) (s : ℂ)
  set E := NormedSpace.exp ((s : ℂ) • Q)
  have e2 : (V * Q * P - D) * (V * E) = V * Q * E - D * V * E := by
    calc (V * Q * P - D) * (V * E) = V * Q * (P * V) * E - D * V * E := by noncomm_ring
      _ = _ := by rw [e, mul_one]
  rw [e2]
  noncomm_ring

end Rest
end Majorants

end ProductFormula
end GibbsDepth
