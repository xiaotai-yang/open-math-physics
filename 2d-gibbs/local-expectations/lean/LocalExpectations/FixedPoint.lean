import LocalExpectations.SignedIntegers
import Mathlib.Analysis.Complex.Basic

/-!
# Fixed-point numbers in circuits

A local computation deals with real and complex numbers that are known up to a small error. This file writes
them as integers divided by `2 ^ n`, and it counts the gates for sums, products and quotients.

* `BitSize.table_finset`, `IntSize.table_finset`: a function of the bits in a finite set `P` can be read from
  a table with `2 ^ #P` entries. `IntSize.sum` and `IntsSize.sum`: finite sums, with a cost that is linear in
  the number of terms.
* `FixSize S s n δ f`: the complex numbers `f x` can be computed at the cost `s`, with `n` binary digits
  after the point and with an error of at most `δ`. `FixSize.sum` and `FixSize.prod` are the rules for finite
  sums and products of numbers of modulus at most one. The errors add up. `FixSize.two_pow_mul`: a
  multiplication by `2 ^ e` is free.
* `RealFixSize S s n δ f`: the same for real numbers, for example for the real part (`FixSize.re`).
* `RealFixSize.quotient`: the quotient of two numbers. The denominator is at least `c > 0`.
* `RealFixSize.exists_nat`: a number in the unit interval, as a natural number `q ≤ 2 ^ n` divided by `2 ^
  n`. `RealFixSize.exists_offset`: a number with a sign in the format of the machine, see `Mem.fixed`.

The namespace `FixedPoint` contains the operations on integers and technical lemmas.
-/

noncomputable section
open Finset

namespace LocalExpectations
open Source
variable {X κ κ' J I K : Type*} {S S' : Source X} {s t r w v n : ℕ}

/-! ### Tables and sums of integers -/

/-- **A table.** A function of the bits `u x i`, `i ∈ P`, costs at most `3 * 2 ^ #P` gates. -/
theorem BitSize.table_finset {ι : Type*} (P : Finset ι) {u : X → ι → Bool}
    (hu : ∀ i ∈ P, (fun x => u x i) ∈ S.wire) (g : (ι → Bool) → Bool)
    (hg : ∀ v v', (∀ i ∈ P, v i = v' i) → g v = g v') :
    BitSize S (3 * 2 ^ #P) fun x => g (u x) := by
  classical
  let e : Fin #P ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let G : (Fin #P → Bool) → Bool := fun y => g fun i => if h : i ∈ P then y (e.symm ⟨i, h⟩) else false
  have h := BitSize.table #P (S := S) (B := fun a x => u x (e a)) (fun a => hu _ (e a).2) G
  refine (h.congr fun x => ?_).mono (Nat.sub_le _ _)
  refine hg _ _ fun i hi => ?_
  beta_reduce
  rw [dif_pos hi, Equiv.apply_symm_apply]

/-- A table of integers with absolute values below `2^w`. -/
theorem IntSize.table_finset {ι : Type*} (P : Finset ι) {u : X → ι → Bool}
    (hu : ∀ i ∈ P, (fun x => u x i) ∈ S.wire) (c : (ι → Bool) → ℤ)
    (hc : ∀ v v', (∀ i ∈ P, v i = v' i) → c v = c v') (hw : ∀ v, |c v| < 2 ^ w) :
    IntSize S (6 * w * 2 ^ #P) fun x => c (u x) := by
  have h := HasSize.of_finset (S := S) (F := fun x (k : Bool × ℕ) => (ipart k.1 (c (u x))).testBit k.2)
    (s := fun _ => 3 * 2 ^ #P) (univ ×ˢ range w) (fun k _ => ?_) fun k hk => ?_
  · refine HasSize.mono h (le_of_eq ?_)
    rw [Finset.sum_const, card_product, Finset.card_univ, Fintype.card_bool, card_range, smul_eq_mul]
    ring
  · exact BitSize.table_finset P hu (fun v => (ipart k.1 (c v)).testBit k.2) fun v v' hv => by
      beta_reduce
      rw [hc v v' hv]
  · have h1 : w ≤ k.2 := not_lt.mp fun h => hk (mem_product.mpr ⟨mem_univ _, mem_range.mpr h⟩)
    have h2 : (fun x => (ipart k.1 (c (u x))).testBit k.2) = fun _ => false :=
      funext fun x => testBit_eq_false_of_lt (ipart_lt (hw _) _) h1
    rw [h2]
    exact S.const_mem_wire false

/-- An integer below `2^w`, or zero. -/
theorem IntSize.ite_zero {a : X → ℤ} {c : X → Bool} (hc : BitSize S r c) (ha : IntSize S s a)
    (hw : ∀ x, |a x| < 2 ^ w) : IntSize S (r + s + 2 * w) fun x => if c x then a x else 0 := by
  have h1 : IntSize S (r + (s + 2 * w)) fun x => if c x then a x else 0 := by
    refine hc.share fun S₁ h₁ hc' => HasSize.share (ha.mono_source h₁) fun S₂ h₂ ha' => ?_
    have hc'' := BitSize.of_mem (wire_subset h₂ hc')
    have h2 (b : Bool) := NatSize.ite_zero hc'' (IntSize.parts ha' b) (w := w) fun x => ipart_lt (hw x) b
    refine HasSize.mono (IntSize.mk (a := fun x => if c x then a x else 0) ((h2 true).congr fun x => ?_)
      ((h2 false).congr fun x => ?_)) (by omega)
    · rcases h : c x <;> simp [h]
    · rcases h : c x <;> simp [h]
  exact h1.mono (by omega)

/-- **Finite sums** of integers, with a cost that is linear in the number of terms. -/
theorem IntSize.sum {a : J → X → ℤ} {s : J → ℕ} (A : Finset J) (h : ∀ j ∈ A, IntSize S (s j) (a j))
    (hw : ∀ x, ∑ j ∈ A, |a j x| < 2 ^ w) :
    IntSize S (∑ j ∈ A, s j + #A * (10 * w) + 14 * w) fun x => ∑ j ∈ A, a j x := by
  classical
  -- all terms
  have h1 : HasSize S (∑ j ∈ A, s j) fun x (k : A × Bool × ℕ) => (ipart k.2.1 (a k.1 x)).testBit k.2.2 := by
    have h2 := HasSize.pi (S := S) (J := A) (s := fun j => s j)
      (F := fun j x (k : Bool × ℕ) => (ipart k.1 (a j x)).testBit k.2) fun j => h j j.2
    rwa [Finset.sum_coe_sort A s] at h2
  have hpart (b : Bool) (x : X) : ∑ j ∈ A, ipart b (a j x) < 2 ^ w := by
    have h2 : ∀ j ∈ A, ((ipart b (a j x) : ℕ) : ℤ) ≤ |a j x| := fun j _ => by
      cases b
      · rw [ipart_false, Int.toNat_eq_max]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      · rw [ipart_true, Int.toNat_eq_max]
        exact max_le (le_abs_self _) (abs_nonneg _)
    have h3 : ((∑ j ∈ A, ipart b (a j x) : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      push_cast
      exact (sum_le_sum h2).trans_lt (hw x)
    exact_mod_cast h3
  have h4 : IntSize S (∑ j ∈ A, s j + (#A * (10 * w) + 14 * w)) fun x => ∑ j ∈ A, a j x := by
    refine HasSize.share h1 fun S₁ _ h1' => ?_
    have h5 (b : Bool) := NatSize.sum (S := S₁) (w := w) (n := fun j x => ipart b (a j x)) (s := fun _ => 0) A
      (fun j hj => h1'.wire fun i => (⟨j, hj⟩, b, i)) (hpart b)
    have h6 := IntSize.of_sub (h5 true) (h5 false) (hpart true) (hpart false)
    refine HasSize.mono (h6.congr fun x => ?_) ?_
    · rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun j _ => (ipart_sub_ipart _).symm
    · simp only [Finset.sum_const, smul_eq_mul, Nat.mul_zero, Nat.zero_add]
      nlinarith
  exact h4.mono (by omega)

/-- **Finite sums** of families of integers, with a cost that is linear in the number of terms. -/
theorem IntsSize.sum [Fintype K] {a : J → X → K → ℤ} {s : J → ℕ} (A : Finset J)
    (h : ∀ j ∈ A, IntsSize S (s j) (a j)) (hw : ∀ x k, ∑ j ∈ A, |a j x k| < 2 ^ w) :
    IntsSize S (∑ j ∈ A, s j + Fintype.card K * (#A * (10 * w) + 14 * w)) fun x k => ∑ j ∈ A, a j x k := by
  classical
  have h1 : HasSize S (∑ j ∈ A, s j) fun x (k : A × K × Bool × ℕ) =>
      (ipart k.2.2.1 (a k.1 x k.2.1)).testBit k.2.2.2 := by
    have h2 := HasSize.pi (S := S) (J := A) (s := fun j => s j)
      (F := fun j x (k : K × Bool × ℕ) => (ipart k.2.1 (a j x k.1)).testBit k.2.2) fun j => h j j.2
    rwa [Finset.sum_coe_sort A s] at h2
  refine HasSize.share h1 fun S₁ _ h1' => ?_
  have h3 := IntsSize.of_forall (S := S₁) (a := fun x k => ∑ j ∈ A, a j x k)
    (s := fun _ => #A * (10 * w) + 14 * w) fun k => ?_
  · refine HasSize.mono h3 (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have h4 := IntSize.sum (S := S₁) (a := fun j x => a j x k) (s := fun _ => 0) A
      (fun j hj => HasSize.wire h1' fun i : Bool × ℕ => (⟨j, hj⟩, k, i)) fun x => hw x k
    exact h4.mono (by simp)

/-! ### Complex numbers in fixed-point form -/

namespace FixedPoint

/-- The complex number with the real part `a true / 2^n` and the imaginary part `a false / 2^n`. -/
def fixC (n : ℕ) (a : Bool → ℤ) : ℂ := ((a true : ℝ) / 2 ^ n : ℝ) + ((a false : ℝ) / 2 ^ n : ℝ) * Complex.I

/-- The real part (for `true`) or the imaginary part (for `false`). -/
def cpart (b : Bool) (z : ℂ) : ℝ := bif b then z.re else z.im

@[simp] theorem cpart_true (z : ℂ) : cpart true z = z.re := rfl
@[simp] theorem cpart_false (z : ℂ) : cpart false z = z.im := rfl

theorem abs_cpart_le (b : Bool) (z : ℂ) : |cpart b z| ≤ ‖z‖ := by
  cases b
  exacts [Complex.abs_im_le_norm z, Complex.abs_re_le_norm z]

theorem cpart_fixC (n : ℕ) (a : Bool → ℤ) (b : Bool) : cpart b (fixC n a) = a b / 2 ^ n := by
  cases b
  · rw [cpart_false, fixC, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add,
      mul_one]
  · rw [cpart_true, fixC, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]

theorem norm_le_of_cpart {z : ℂ} {r : ℝ} (h : ∀ b, |cpart b z| ≤ r) : ‖z‖ ≤ 2 * r := by
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  have h2 := h true
  have h3 := h false
  rw [cpart_true] at h2
  rw [cpart_false] at h3
  linarith

theorem cpart_sub (b : Bool) (z z' : ℂ) : cpart b (z - z') = cpart b z - cpart b z' := by cases b <;> simp

theorem cpart_sum (b : Bool) (A : Finset J) (z : J → ℂ) :
    cpart b (∑ j ∈ A, z j) = ∑ j ∈ A, cpart b (z j) := by
  cases b <;> simp

/-- The rounded real and imaginary part at the scale `2^n`. -/
def roundC (n : ℕ) (z : ℂ) (b : Bool) : ℤ := ⌊cpart b z * 2 ^ n⌋

theorem norm_sub_roundC_le (n : ℕ) (z : ℂ) : ‖z - fixC n (roundC n z)‖ ≤ 2 * (1 / 2 ^ n) := by
  refine norm_le_of_cpart fun b => ?_
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le (cpart b z * 2 ^ n)
  have h2 := Int.lt_floor_add_one (cpart b z * 2 ^ n)
  rw [cpart_sub, cpart_fixC, roundC]
  have h3 : cpart b z - (⌊cpart b z * 2 ^ n⌋ : ℝ) / 2 ^ n =
      (cpart b z * 2 ^ n - ⌊cpart b z * 2 ^ n⌋) / 2 ^ n := by
    field_simp
  rw [h3, abs_of_nonneg (div_nonneg (by linarith) h0.le)]
  exact div_le_div_of_nonneg_right (by linarith) h0.le

/-- The integers are not larger than the number. -/
theorem abs_lt_of_norm_sub_le {n e : ℕ} {z : ℂ} {a : Bool → ℤ} {B δ : ℝ} (hz : ‖z‖ ≤ B)
    (h : ‖z - fixC n a‖ ≤ δ) (hB : B + δ < 2 ^ e) (b : Bool) : |a b| < 2 ^ (n + e) := by
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : |(a b : ℝ) / 2 ^ n| ≤ B + δ := by
    rw [← cpart_fixC]
    refine (abs_cpart_le b _).trans ?_
    calc ‖fixC n a‖ = ‖z - (z - fixC n a)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + ‖z - fixC n a‖ := norm_sub_le _ _
      _ ≤ B + δ := add_le_add hz h
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at h1
  have h2 : |(a b : ℝ)| < 2 ^ (n + e) := by
    refine h1.trans_lt ?_
    rw [pow_add, mul_comm ((2 : ℝ) ^ n)]
    exact mul_lt_mul_of_pos_right hB h0
  exact_mod_cast h2

theorem abs_roundC_lt {n e : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 2 ^ e) (b : Bool) :
    |roundC n z b| < 2 ^ (n + (e + 2)) := by
  refine abs_lt_of_norm_sub_le (B := 2 ^ e) (δ := 2 * (1 / 2 ^ n)) hz (norm_sub_roundC_le n z) ?_ b
  have h1 : (1 : ℝ) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
  rw [pow_add]
  linarith

theorem fixC_sum (n : ℕ) (A : Finset J) (a : J → Bool → ℤ) :
    fixC n (fun b => ∑ j ∈ A, a j b) = ∑ j ∈ A, fixC n (a j) := by
  have h (z z' : ℂ) (hz : ∀ b, cpart b z = cpart b z') : z = z' := Complex.ext (hz true) (hz false)
  refine h _ _ fun b => ?_
  rw [cpart_sum, cpart_fixC]
  simp only [cpart_fixC]
  push_cast
  rw [Finset.sum_div]

theorem fixC_ite (n : ℕ) (c : Prop) [Decidable c] (a : Bool → ℤ) :
    fixC n (fun b => if c then a b else 0) = if c then fixC n a else 0 := by
  split_ifs
  · rfl
  · simp [fixC]

/-- The product of two complex numbers in fixed-point form, with one rounding of each part. -/
def mulC (n : ℕ) (a a' : Bool → ℤ) (b : Bool) : ℤ :=
  (if b then a true * a' true + -a false * a' false else a true * a' false + a false * a' true).tdiv (2 ^ n)

theorem norm_mul_sub_mulC_le (n : ℕ) (a a' : Bool → ℤ) :
    ‖fixC n a * fixC n a' - fixC n (mulC n a a')‖ ≤ 2 * (1 / 2 ^ n) := by
  refine norm_le_of_cpart fun b => ?_
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := abs_div_sub_tdiv_le (if b then a true * a' true + -a false * a' false else
    a true * a' false + a false * a' true) n
  rw [cpart_sub, cpart_fixC, mulC]
  have h2 : cpart b (fixC n a * fixC n a') = ((if b then a true * a' true + -a false * a' false else
      a true * a' false + a false * a' true : ℤ) : ℝ) / 2 ^ n / 2 ^ n := by
    cases b
    · simp only [cpart_false, Complex.mul_im, Bool.false_eq_true, if_false]
      have h3 := cpart_fixC n a true
      have h4 := cpart_fixC n a false
      have h5 := cpart_fixC n a' true
      have h6 := cpart_fixC n a' false
      simp only [cpart_true, cpart_false] at h3 h4 h5 h6
      rw [h3, h4, h5, h6]
      push_cast
      field_simp
    · simp only [cpart_true, Complex.mul_re, if_true]
      have h3 := cpart_fixC n a true
      have h4 := cpart_fixC n a false
      have h5 := cpart_fixC n a' true
      have h6 := cpart_fixC n a' false
      simp only [cpart_true, cpart_false] at h3 h4 h5 h6
      rw [h3, h4, h5, h6]
      push_cast
      field_simp
      ring
  rw [h2, ← sub_div, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right h1 h0.le

end FixedPoint

open FixedPoint

/-- The cost of a complex multiplication. -/
theorem IntsSize.mulC {a a' : X → Bool → ℤ} (ha : IntsSize S s a) (ha' : IntsSize S t a') (n : ℕ)
    (haw : ∀ x b, |a x b| < 2 ^ w) (haw' : ∀ x b, |a' x b| < 2 ^ w) :
    IntsSize S (s + t + 2700 * (w + 1) ^ 2) fun x => FixedPoint.mulC n (a x) (a' x) := by
  have h1 : IntsSize S (s + (t + 2700 * (w + 1) ^ 2)) fun x => FixedPoint.mulC n (a x) (a' x) := by
    refine HasSize.share ha fun S₁ h₁ ha₁ => HasSize.share (HasSize.mono_source ha' h₁) fun S₂ h₂ ha₂ => ?_
    replace ha₁ := HasSize.mono_source ha₁ h₂
    have h3 := IntsSize.of_forall (S := S₂) (a := fun x => FixedPoint.mulC n (a x) (a' x))
      (s := fun _ => 1350 * (w + 1) ^ 2) fun b => ?_
    · refine HasSize.mono h3 (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
      ring
    · have h4 := IntSize.sum_mul (S := S₂) (s := 0) (t := 0) (w := w)
        (a := fun x (c : Bool) => if b then (if c then a x true else -a x false)
          else (if c then a x true else a x false))
        (b := fun x (c : Bool) => if b then (if c then a' x true else a' x false)
          else (if c then a' x false else a' x true))
        (IntsSize.of_wires ha₁ fun c => by
          cases b <;> cases c
          · exact Or.inl ⟨false, fun _ => rfl⟩
          · exact Or.inl ⟨true, fun _ => rfl⟩
          · exact Or.inr (Or.inl ⟨false, fun _ => rfl⟩)
          · exact Or.inl ⟨true, fun _ => rfl⟩)
        (IntsSize.of_wires ha₂ fun c => by
          cases b <;> cases c
          · exact Or.inl ⟨true, fun _ => rfl⟩
          · exact Or.inl ⟨false, fun _ => rfl⟩
          · exact Or.inl ⟨false, fun _ => rfl⟩
          · exact Or.inl ⟨true, fun _ => rfl⟩)
        univ (fun x c _ => by cases b <;> cases c <;> simp [haw]) fun x c _ => by
          cases b <;> cases c <;> simp [haw']
      refine ((IntSize.tdiv_two_pow h4 n).congr fun x => ?_).mono (le_of_eq ?_)
      · rw [Fintype.sum_bool]
        cases b
        · simp only [FixedPoint.mulC, Bool.false_eq_true, if_false, if_true]
        · simp only [FixedPoint.mulC, if_true, Bool.false_eq_true, if_false]
      · rw [Finset.card_univ, Fintype.card_bool]
        ring
  exact h1.mono (by omega)

/-- **Complex numbers in fixed-point form.** The integers `a x` can be computed at the cost `s`, and at the
scale `2^n` they are within `δ` of `f x`. -/
def FixSize (S : Source X) (s n : ℕ) (δ : ℝ) (f : X → ℂ) : Prop :=
  ∃ a : X → Bool → ℤ, IntsSize S s a ∧ ∀ x, ‖f x - fixC n (a x)‖ ≤ δ

/-! ### Rules for numbers in fixed-point form -/

namespace FixSize
variable {f g : X → ℂ} {δ δ' : ℝ}

theorem mono (hf : FixSize S s n δ f) (hs : s ≤ t) (hδ : δ ≤ δ') : FixSize S t n δ' f := by
  obtain ⟨a, h1, h2⟩ := hf
  exact ⟨a, h1.mono hs, fun x => (h2 x).trans hδ⟩

theorem mono_source (hf : FixSize S s n δ f) (hS : S ≤ S') : FixSize S' s n δ f := by
  obtain ⟨a, h1, h2⟩ := hf
  exact ⟨a, h1.mono_source hS, h2⟩

theorem congr (hf : FixSize S s n δ f) (h : ∀ x, g x = f x) : FixSize S s n δ g := by
  rwa [show g = f from funext h]

/-- Constants are free. -/
theorem const (S : Source X) (n : ℕ) (c : ℂ) : FixSize S 0 n (2 * (1 / 2 ^ n)) fun _ => c :=
  ⟨fun _ => roundC n c, HasSize.const S _, fun _ => norm_sub_roundC_le n c⟩

/-- Integers are exact. -/
theorem natCast (S : Source X) (n c : ℕ) : FixSize S 0 n 0 fun _ => (c : ℂ) := by
  refine ⟨fun _ b => if b then c * 2 ^ n else 0, HasSize.const S fun k : Bool × Bool × ℕ =>
    (ipart k.2.1 (if k.1 then (c : ℤ) * 2 ^ n else 0)).testBit k.2.2, fun _ => ?_⟩
  rw [norm_le_zero_iff, sub_eq_zero]
  simp [fixC]

theorem zero (S : Source X) (n : ℕ) : FixSize S 0 n 0 fun _ => (0 : ℂ) := by
  simpa using natCast S n 0

theorem one (S : Source X) (n : ℕ) : FixSize S 0 n 0 fun _ => (1 : ℂ) := by
  simpa using natCast S n 1

/-- **Finite sums** of numbers of modulus at most one. -/
theorem sum {f : J → X → ℂ} {s : J → ℕ} (A : Finset J) (h : ∀ j ∈ A, FixSize S (s j) n δ (f j)) (hδ : δ ≤ 1)
    (hf : ∀ j ∈ A, ∀ x, ‖f j x‖ ≤ 1) (hA : #A < 2 ^ v) :
    FixSize S (∑ j ∈ A, s j + 2 * (#A * (10 * (n + 2 + v)) + 14 * (n + 2 + v))) n (#A * δ)
      fun x => ∑ j ∈ A, f j x := by
  classical
  have h1 (j : J) : ∃ a : X → Bool → ℤ, j ∈ A → IntsSize S (s j) a ∧ ∀ x, ‖f j x - fixC n (a x)‖ ≤ δ := by
    by_cases hj : j ∈ A
    · obtain ⟨a, ha⟩ := h j hj
      exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ _ => 0, fun hj' => absurd hj' hj⟩
  choose a ha using h1
  have hab : ∀ j ∈ A, ∀ x b, |a j x b| ≤ 2 ^ (n + 2) := fun j hj x b =>
    (abs_lt_of_norm_sub_le (hf j hj x) ((ha j hj).2 x) (by linarith) b).le
  refine ⟨fun x b => ∑ j ∈ A, a j x b, ?_, fun x => ?_⟩
  · refine HasSize.mono (IntsSize.sum (w := n + 2 + v) A (fun j hj => (ha j hj).1) fun x b => ?_) ?_
    · refine (sum_le_card_nsmul _ _ _ fun j hj => hab j hj x b).trans_lt ?_
      rw [nsmul_eq_mul, pow_add _ (n + 2) v, mul_comm]
      have h2 : (#A : ℤ) < 2 ^ v := by exact_mod_cast hA
      exact mul_lt_mul_of_pos_left h2 (by positivity)
    · rw [Fintype.card_bool]
  · beta_reduce
    rw [fixC_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun j hj => (ha j hj).2 x)

/-- **Finite products** of numbers of modulus at most one. -/
theorem prod {f : ℕ → X → ℂ} {s : ℕ → ℕ} (N : ℕ) (h : ∀ j < N, FixSize S (s j) n δ (f j)) (hδ0 : 0 ≤ δ)
    (hδ : N * (2 * δ + 2 * (1 / 2 ^ n)) ≤ 1) (hf : ∀ j < N, ∀ x, ‖f j x‖ ≤ 1) :
    FixSize S (∑ j ∈ range N, (s j + 2700 * (n + 3) ^ 2)) n (N * (2 * δ + 2 * (1 / 2 ^ n)))
      fun x => ∏ j ∈ range N, f j x := by
  have h1 (j : ℕ) : ∃ a : X → Bool → ℤ, j < N → IntsSize S (s j) a ∧ ∀ x, ‖f j x - fixC n (a x)‖ ≤ δ := by
    by_cases hj : j < N
    · obtain ⟨a, ha⟩ := h j hj
      exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ _ => 0, fun hj' => absurd hj' hj⟩
  choose a ha using h1
  obtain ⟨one, h1s, h1e⟩ := FixSize.one S n
  -- the partial products
  obtain ⟨P, hP0, hP⟩ : ∃ P : ℕ → X → Bool → ℤ,
      P 0 = one ∧ ∀ j, P (j + 1) = fun x => mulC n (P j x) (a j x) :=
    ⟨fun j => Nat.rec one (fun j p x => mulC n (p x) (a j x)) j, rfl, fun _ => rfl⟩
  set η : ℝ := 2 * δ + 2 * (1 / 2 ^ n) with hη
  have hη0 : 0 ≤ η := by positivity
  have hprod : ∀ j ≤ N, ∀ x, ‖∏ i ∈ range j, f i x‖ ≤ 1 := fun j hj x => by
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i hi => hf i ((mem_range.mp hi).trans_le hj) x
  have hle : ∀ j ≤ N, (j : ℝ) * η ≤ 1 := fun j hj =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hη0).trans hδ
  have herr : ∀ j ≤ N, ∀ x, ‖∏ i ∈ range j, f i x - fixC n (P j x)‖ ≤ j * η := by
    intro j
    induction j with
    | zero =>
      intro _ x
      have h2 := h1e x
      rw [hP0, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_mul]
      exact h2
    | succ j ih =>
      intro hj x
      have h2 := ih (by omega) x
      have h3 := (ha j (by omega)).2 x
      have h4 := norm_mul_sub_mulC_le n (P j x) (a j x)
      have h5 := hprod j (by omega) x
      have h6 := hle j (by omega)
      have h7 := hf j (by omega) x
      rw [hP, Finset.prod_range_succ]
      beta_reduce
      set p := ∏ i ∈ range j, f i x
      set p' := fixC n (P j x)
      set q := fixC n (a j x)
      have h8 : p * f j x - fixC n (mulC n (P j x) (a j x)) =
          (p - p') * f j x + p' * (f j x - q) + (p' * q - fixC n (mulC n (P j x) (a j x))) := by ring
      have h9 : ‖p'‖ ≤ 2 := by
        calc ‖p'‖ = ‖p - (p - p')‖ := by rw [sub_sub_cancel]
          _ ≤ ‖p‖ + ‖p - p'‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      rw [h8]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul, norm_mul]
      have h10 : ‖p - p'‖ * ‖f j x‖ ≤ j * η * 1 := mul_le_mul h2 h7 (norm_nonneg _) (by positivity)
      have h11 : ‖p'‖ * ‖f j x - q‖ ≤ 2 * δ := mul_le_mul h9 h3 (norm_nonneg _) (by norm_num)
      push_cast
      rw [add_mul, one_mul]
      linarith
  refine ⟨P N, ?_, herr N le_rfl⟩
  have hδ1 : ∀ j < N, δ ≤ 1 := fun j hj => by
    have h2 := hle 1 (by omega)
    have h3 : (0 : ℝ) < 1 / 2 ^ n := by positivity
    rw [Nat.cast_one, one_mul] at h2
    linarith
  have hloop := HasSize.loop (S := S) (s := 0)
    (St := fun j x (k : Bool × Bool × ℕ) => (ipart k.2.1 (P j x k.1)).testBit k.2.2)
    (c := fun j => s j + 2700 * (n + 3) ^ 2) (by beta_reduce; rw [hP0]; exact h1s) N fun j hj S₁ h₁ hs => ?_
  · exact HasSize.mono hloop (Nat.zero_add _).le
  · have h2 := IntsSize.mulC (w := n + 2) (n := n) (a := P j) (a' := a j) hs
      (HasSize.mono_source (ha j hj).1 h₁)
      (fun x b => abs_lt_of_norm_sub_le (hprod j hj.le x) (herr j hj.le x) (by linarith [hle j hj.le]) b)
      fun x b => abs_lt_of_norm_sub_le (hf j hj x) ((ha j hj).2 x) (by linarith [hδ1 j hj]) b
    have h3 : IntsSize S₁ (s j + 2700 * (n + 3) ^ 2) (P (j + 1)) := by
      rw [hP]
      exact h2.mono (by rw [Nat.zero_add])
    exact h3

/-- Multiplication by a power of two is free. -/
theorem two_pow_mul (hf : FixSize S s n δ f) (e : ℕ) : FixSize S s n (2 ^ e * δ) fun x => 2 ^ e * f x := by
  obtain ⟨a, h1, h2⟩ := hf
  refine ⟨fun x b => 2 ^ e * a x b, h1.shiftLeft e, fun x => ?_⟩
  have h3 : fixC n (fun b => 2 ^ e * a x b) = 2 ^ e * fixC n (a x) := by
    simp only [fixC]
    push_cast
    ring
  beta_reduce
  rw [h3, ← mul_sub, norm_mul, norm_pow, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (h2 x) (by positivity)

end FixSize

/-! ### Real numbers in fixed-point form, and quotients -/

/-- **Real numbers in fixed-point form.** The integers `a x` can be computed at the cost `s`, and `a x / 2^n`
is within `δ` of `f x`. -/
def RealFixSize (S : Source X) (s n : ℕ) (δ : ℝ) (f : X → ℝ) : Prop :=
  ∃ a : X → ℤ, IntSize S s a ∧ ∀ x, |f x - a x / 2 ^ n| ≤ δ

/-- The real part and the imaginary part. -/
theorem FixSize.cpart {δ : ℝ} {f : X → ℂ} (hf : FixSize S s n δ f) (b : Bool) :
    RealFixSize S s n δ fun x => FixedPoint.cpart b (f x) := by
  obtain ⟨a, h1, h2⟩ := hf
  refine ⟨fun x => a x b, h1.single b, fun x => ?_⟩
  beta_reduce
  rw [← cpart_fixC, ← cpart_sub]
  exact (abs_cpart_le b _).trans (h2 x)

theorem FixSize.re {δ : ℝ} {f : X → ℂ} (hf : FixSize S s n δ f) : RealFixSize S s n δ fun x => (f x).re :=
  hf.cpart true

namespace IntSize
variable {a b : X → ℤ}

/-- A natural number `d > 0` divides the positive part and the negative part. -/
theorem ipart_tdiv_nat (c : ℤ) (d : ℕ) (b : Bool) : ipart b (c.tdiv d) = ipart b c / d := by
  have h3 (c : ℤ) : (c.tdiv d).toNat = c.toNat / d := by
    rcases le_total 0 c with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [Int.tdiv_eq_ediv_of_nonneg h, ← Int.natCast_div, Int.toNat_natCast, Int.toNat_natCast]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
      have h4 : c = -(k : ℤ) := by omega
      have h5 : (0 : ℤ) ≤ (k : ℤ).tdiv d := Int.tdiv_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg d)
      rw [h4, Int.neg_tdiv, Int.toNat_eq_zero.mpr (by omega), Int.toNat_eq_zero.mpr (by omega), Nat.zero_div]
  cases b
  · rw [ipart_false, ipart_false, ← Int.neg_tdiv, h3]
  · rw [ipart_true, ipart_true, h3]

/-- **Division** of an integer by a positive natural number, rounded towards zero. -/
theorem tdiv_nat {d : X → ℕ} (ha : IntSize S s a) (hd : NatSize S t d) (haw : ∀ x, |a x| < 2 ^ w)
    (hdv : ∀ x, d x < 2 ^ v) (hd0 : ∀ x, 0 < d x) :
    IntSize S (s + t + 2 * (w * (14 * (v + 1)))) fun x => (a x).tdiv (d x) := by
  have h1 : IntSize S (s + (t + 2 * (w * (14 * (v + 1))))) fun x => (a x).tdiv (d x) := by
    refine HasSize.share ha fun S₁ h₁ ha' => HasSize.share (HasSize.mono_source hd h₁) fun S₂ h₂ hd' => ?_
    have h3 (b : Bool) := NatSize.div (S := S₂) (IntSize.parts (IntSize.mono_source ha' h₂) b) hd'
      (fun x => ipart_lt (haw x) b) hdv hd0
    refine HasSize.mono (IntSize.mk (a := fun x => (a x).tdiv (d x)) ((h3 true).congr fun x => ?_)
      ((h3 false).congr fun x => ?_)) (by omega)
    · rw [ipart_tdiv_nat]
    · rw [ipart_tdiv_nat]
  exact h1.mono (by omega)

/-- The test `a < b`. -/
theorem lt (ha : IntSize S s a) (hb : IntSize S t b) (haw : ∀ x, |a x| < 2 ^ w) (hbw : ∀ x, |b x| < 2 ^ w) :
    BitSize S (s + t + 35 * (w + 1)) fun x => decide (a x < b x) := by
  have hw2 (x : X) : ∑ c : Bool, |bif c then b x else -a x| < 2 ^ (w + 1) := by
    rw [Fintype.sum_bool, cond_true, cond_false, abs_neg, pow_succ]
    linarith [haw x, hbw x]
  have h1 := IntSize.sum (S := S) (J := Bool) (a := fun c x => bif c then b x else -a x) (w := w + 1)
    (s := fun c => bif c then t else s) univ (fun c _ => by
      cases c
      · exact ha.neg
      · exact hb) hw2
  have h2 := h1.pos (w := w + 1) fun x => (Finset.abs_sum_le_sum_abs _ _).trans_lt (hw2 x)
  refine (h2.congr fun x => ?_).mono ?_
  · rw [Fintype.sum_bool]
    beta_reduce
    rw [cond_true, cond_false, ← sub_eq_add_neg]
    exact decide_eq_decide.mpr sub_pos.symm
  · rw [Fintype.sum_bool, Finset.card_univ, Fintype.card_bool, cond_true, cond_false]
    omega

/-- An integer between zero and `2^n`, as a natural number. All other integers are moved to the nearer end. -/
theorem clamp (ha : IntSize S s a) (haw : ∀ x, |a x| < 2 ^ w) (hn : n < w) :
    NatSize S (s + 9 * w) fun x => min (a x).toNat (2 ^ n) :=
  ((IntSize.parts ha true).min (NatSize.const S (2 ^ n)) (fun x => ipart_lt (haw x) true)
    fun _ => Nat.pow_lt_pow_right (by norm_num) hn).mono (by omega)

end IntSize

/-- The error of a division, rounded towards zero. -/
theorem FixedPoint.abs_div_sub_tdiv_nat_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    |(a : ℝ) / d - (a.tdiv d : ℤ)| ≤ 1 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Int.mul_tdiv_add_tmod a d
  have h2 : |a.tmod d| < d := by
    rw [Int.abs_eq_natAbs, Int.natAbs_tmod, Int.natAbs_natCast]
    exact_mod_cast Nat.mod_lt _ hd
  have h4 : (a : ℝ) = d * (a.tdiv d : ℤ) + (a.tmod d : ℤ) := by exact_mod_cast h1.symm
  have h3 : (a : ℝ) / d - (a.tdiv d : ℤ) = (a.tmod d : ℤ) / d := by
    conv_lhs => rw [h4]
    field_simp
    ring
  rw [h3, abs_div, abs_of_pos h0, div_le_one h0]
  exact_mod_cast h2.le

namespace RealFixSize
variable {f g h : X → ℝ} {δ δ' : ℝ}

theorem mono (hf : RealFixSize S s n δ f) (hs : s ≤ t) (hδ : δ ≤ δ') : RealFixSize S t n δ' f := by
  obtain ⟨a, h1, h2⟩ := hf
  exact ⟨a, h1.mono hs, fun x => (h2 x).trans hδ⟩

theorem mono_source (hf : RealFixSize S s n δ f) (hS : S ≤ S') : RealFixSize S' s n δ f := by
  obtain ⟨a, h1, h2⟩ := hf
  exact ⟨a, h1.mono_source hS, h2⟩

theorem congr (hf : RealFixSize S s n δ f) (h : ∀ x, g x = f x) : RealFixSize S s n δ g := by
  rwa [show g = f from funext h]

theorem _root_.LocalExpectations.FixedPoint.abs_int_lt {n e : ℕ} {z B δ : ℝ} {a : ℤ} (hz : |z| ≤ B)
    (h : |z - a / 2 ^ n| ≤ δ) (hB : B + δ < 2 ^ e) : |a| < 2 ^ (n + e) := by
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : |(a : ℝ) / 2 ^ n| ≤ B + δ := by
    calc |(a : ℝ) / 2 ^ n| = |z - (z - a / 2 ^ n)| := by rw [sub_sub_cancel]
      _ ≤ |z| + |z - a / 2 ^ n| := abs_sub _ _
      _ ≤ B + δ := add_le_add hz h
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at h1
  have h2 : |(a : ℝ)| < 2 ^ (n + e) := by
    refine h1.trans_lt ?_
    rw [pow_add, mul_comm ((2 : ℝ) ^ n)]
    exact mul_lt_mul_of_pos_right hB h0
  exact_mod_cast h2

/-- **The quotient of two numbers.** The denominator is at least `c`, and the quotient is at most `B`. -/
theorem quotient (hg : RealFixSize S s n δ g) (hh : RealFixSize S t n δ h) {c B : ℝ} {e : ℕ} (hc : 0 < c)
    (hδ : δ ≤ c / 2) (hch : ∀ x, c ≤ h x) (hB : ∀ x, |g x| ≤ B * h x) (hge : ∀ x, |g x| + δ < 2 ^ e)
    (hhe : ∀ x, h x + δ < 2 ^ e) :
    RealFixSize S (s + t + 56 * (n + e + 1) ^ 2) n (2 * (1 + B) * δ / c + 1 / 2 ^ n) fun x => g x / h x := by
  obtain ⟨a, ha, ha'⟩ := hg
  obtain ⟨b, hb, hb'⟩ := hh
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hh0 (x) : 0 < h x := hc.trans_le (hch x)
  have haw (x) : |a x| < 2 ^ (n + e) := abs_int_lt le_rfl (ha' x) (hge x)
  have hbw (x) : |b x| < 2 ^ (n + e) := abs_int_lt (abs_of_pos (hh0 x)).le (hb' x) (hhe x)
  have hb1 (x) : c / 2 ≤ b x / 2 ^ n := by
    have := (abs_le.mp (hb' x)).2
    linarith [hch x]
  have hb0 (x) : 0 < b x := by
    have h1 : (0 : ℝ) < b x := by
      have := (lt_div_iff₀ h2n).mp ((half_pos hc).trans_le (hb1 x))
      rwa [zero_mul] at this
    exact_mod_cast h1
  have hbN (x) : (((b x).toNat : ℕ) : ℤ) = b x := Int.toNat_of_nonneg (hb0 x).le
  refine ⟨fun x => (2 ^ n * a x).tdiv ((b x).toNat : ℕ), ?_, fun x => ?_⟩
  · refine (IntSize.tdiv_nat (w := n + (n + e)) (v := n + e) (ha.shiftLeft n) (IntSize.parts hb true)
      (fun x => ?_) (fun x => ipart_lt (hbw x) true) fun x => ?_).mono ?_
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ n), pow_add _ n (n + e)]
      exact mul_lt_mul_of_pos_left (haw x) (by positivity)
    · rw [ipart_true]
      have := hb0 x
      omega
    · nlinarith [Nat.zero_le n, Nat.zero_le e]
  · beta_reduce
    have hbR : (((b x).toNat : ℕ) : ℝ) = b x := by exact_mod_cast hbN x
    have h1 := abs_div_sub_tdiv_nat_le (2 ^ n * a x) (d := (b x).toNat) (by have := hb0 x; omega)
    rw [hbR] at h1
    push_cast at h1
    set q : ℝ := (((2 ^ n * a x).tdiv ((b x).toNat : ℕ) : ℤ) : ℝ) with hq
    set u : ℝ := a x / 2 ^ n with hu
    set v : ℝ := b x / 2 ^ n with hv
    have hv0 : 0 < v := (half_pos hc).trans_le (hb1 x)
    have hbx : (0 : ℝ) < b x := by exact_mod_cast hb0 x
    have h2 : |u / v - q / 2 ^ n| ≤ 1 / 2 ^ n := by
      have h3 : u / v - q / 2 ^ n = (2 ^ n * a x / b x - q) / 2 ^ n := by
        rw [hu, hv]
        field_simp
      rw [h3, abs_div, abs_of_pos h2n]
      exact div_le_div_of_nonneg_right h1 h2n.le
    have h4 : |g x / h x - u / v| ≤ 2 * (1 + B) * δ / c := by
      have h5 : g x / h x - u / v = (g x * (v - h x) + (g x - u) * h x) / (h x * v) := by
        have := (hh0 x).ne'
        have := hv0.ne'
        field_simp
        ring
      have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (ha' x)
      have h6 : |g x * (v - h x) + (g x - u) * h x| ≤ (1 + B) * δ * h x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (hh0 x), abs_sub_comm v]
        have h7 : |g x| * |h x - v| ≤ B * h x * δ :=
          mul_le_mul (hB x) (hb' x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))
        have h8 : |g x - u| * h x ≤ δ * h x := mul_le_mul_of_nonneg_right (ha' x) (hh0 x).le
        linarith
      have hB0 : 0 ≤ 1 + B := by
        by_contra h9
        have h10 := (abs_nonneg _).trans (hB x)
        have h11 := mul_neg_of_neg_of_pos (show B < 0 by linarith [not_le.mp h9]) (hh0 x)
        linarith
      rw [h5, abs_div, abs_of_pos (mul_pos (hh0 x) hv0), div_le_div_iff₀ (mul_pos (hh0 x) hv0) hc]
      calc _ ≤ (1 + B) * δ * h x * c := mul_le_mul_of_nonneg_right h6 hc.le
        _ ≤ (1 + B) * δ * h x * (2 * v) := by
          refine mul_le_mul_of_nonneg_left (by linarith [hb1 x]) ?_
          have := (hh0 x).le
          positivity
        _ = _ := by ring
    calc |g x / h x - q / 2 ^ n| = |(g x / h x - u / v) + (u / v - q / 2 ^ n)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h4 h2)

/-- **A probability as a natural number.** Let `f` be known up to `δ`. The result is a number `q x ≤ 2 ^ n`.
For every `y` in the unit interval, the distance of `q x / 2 ^ n` and `y` is at most `|f x - y| + δ`. So `f`
may be an approximation of a probability, and it may lie outside of the unit interval. -/
theorem exists_nat {f : X → ℝ} {δ : ℝ} (hf : RealFixSize S s n δ f) {e : ℕ}
    (he : ∀ x, |f x| + δ < 2 ^ (e + 1)) :
    ∃ q : X → ℕ, NatSize S (s + 9 * (n + (e + 1))) q ∧ (∀ x, q x ≤ 2 ^ n) ∧
      ∀ x y, 0 ≤ y → y ≤ 1 → |(q x : ℝ) / 2 ^ n - y| ≤ |f x - y| + δ := by
  obtain ⟨a, ha, ha'⟩ := hf
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨_, ha.clamp (fun x => abs_int_lt le_rfl (ha' x) (he x)) (by omega), fun x => min_le_right _ _,
    fun x y h4 h5 => ?_⟩
  have h3 : |(a x : ℝ) / 2 ^ n - y| ≤ |f x - y| + δ := by
    have h6 : (a x : ℝ) / 2 ^ n - y = (f x - y) - (f x - a x / 2 ^ n) := by ring
    rw [h6]
    exact (abs_sub _ _).trans (add_le_add le_rfl (ha' x))
  refine le_trans ?_ h3
  rcases le_total (a x) 0 with h6 | h6
  · rw [Int.toNat_eq_zero.mpr h6, Nat.zero_min, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg h4]
    have h7 : (a x : ℝ) / 2 ^ n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h6) h2n.le
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h7 : (((a x).toNat : ℕ) : ℝ) = a x := by exact_mod_cast Int.toNat_of_nonneg h6
    rcases le_total (a x).toNat (2 ^ n) with h8 | h8
    · rw [min_eq_left h8, h7]
    · rw [min_eq_right h8, Nat.cast_pow, Nat.cast_ofNat, div_self h2n.ne', abs_of_nonneg (by linarith)]
      have h9 : (1 : ℝ) ≤ a x / 2 ^ n := by
        rw [one_le_div h2n, ← h7]
        exact_mod_cast h8
      exact le_trans (by linarith) (le_abs_self _)

/-- **The format of the machine.** A number of modulus below `2 ^ (e + 1)` can be written as `N x / 2^n -
2^(e+1)`, with a natural number `N x < 2 ^ (n + e + 2)`. This is the format of `Mem.fixed`. -/
theorem exists_offset (hf : RealFixSize S s n δ f) {e : ℕ} (he : ∀ x, |f x| + δ < 2 ^ (e + 1)) :
    ∃ N : X → ℕ, NatSize S (s + 12 * (n + e + 2)) N ∧ (∀ x, N x < 2 ^ (n + e + 2)) ∧
      ∀ x, |f x - ((N x : ℝ) - 2 ^ (n + e + 1)) / 2 ^ n| ≤ δ := by
  obtain ⟨a, h1, h2⟩ := hf
  have hw (x) : |a x| < 2 ^ (n + (e + 1)) := abs_int_lt le_rfl (h2 x) (he x)
  refine ⟨_, (h1.offset hw).mono (by omega), fun x => ?_, fun x => ?_⟩
  · have h3 := abs_lt.mp (hw x)
    have h4 : (((a x + 2 ^ (n + (e + 1))).toNat : ℕ) : ℤ) < ((2 ^ (n + e + 2) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      rw [show n + e + 2 = n + (e + 1) + 1 by omega, pow_succ]
      linarith
    exact_mod_cast h4
  · have h3 := abs_lt.mp (hw x)
    have h4 : (((a x + 2 ^ (n + (e + 1))).toNat : ℕ) : ℝ) = a x + 2 ^ (n + (e + 1)) := by
      have h5 : (((a x + 2 ^ (n + (e + 1))).toNat : ℕ) : ℤ) = a x + 2 ^ (n + (e + 1)) :=
        Int.toNat_of_nonneg (by linarith)
      exact_mod_cast h5
    rw [h4, show n + e + 1 = n + (e + 1) by omega, add_sub_cancel_right]
    exact h2 x

end RealFixSize

end LocalExpectations
