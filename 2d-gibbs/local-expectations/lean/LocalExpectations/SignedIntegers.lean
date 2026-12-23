import LocalExpectations.BinaryNumbers
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integers with a sign

`IntSize S s a` says that the binary digits of the positive part and of the negative part of the integer `a
x` can be computed from the source `S` at the cost `s`. In this form a change of the sign is free, and all
operations reduce to natural numbers. `IntsSize S s a` is the same for a family `a x j` that is computed
together.

* Free: `const`, `neg`, `tdiv_two_pow` (division by `2^j`, rounded towards zero), `shiftLeft`, and for
  families `wire`, `of_wires`.
* `sum_mul`: finite sums of products. `const_tdiv`: division of a constant by an integer.
* `natAbs`, `pos` (the test `0 < a`), and `offset`: the number `a + 2^w`, the format of `Mem.fixed`.
-/

noncomputable section
open Finset

namespace LocalExpectations
open Source
variable {X κ κ' J I : Type*} {S S' : Source X} {s t r w v : ℕ}

/-- The positive part (for `true`) and the negative part (for `false`) of an integer. -/
def ipart (b : Bool) (a : ℤ) : ℕ := bif b then a.toNat else (-a).toNat

@[simp] theorem ipart_true (a : ℤ) : ipart true a = a.toNat := rfl
@[simp] theorem ipart_false (a : ℤ) : ipart false a = (-a).toNat := rfl

/-- **Integers.** The binary digits of the positive part and of the negative part of `a x` can be computed at
the cost `s`. -/
def IntSize (S : Source X) (s : ℕ) (a : X → ℤ) : Prop :=
  HasSize S s fun x (k : Bool × ℕ) => (ipart k.1 (a x)).testBit k.2

/-- **Families of integers**, computed together at the cost `s`. -/
def IntsSize (S : Source X) (s : ℕ) (a : X → J → ℤ) : Prop :=
  HasSize S s fun x (k : J × Bool × ℕ) => (ipart k.2.1 (a x k.1)).testBit k.2.2

theorem ipart_lt {a : ℤ} {w : ℕ} (h : |a| < 2 ^ w) (b : Bool) : ipart b a < 2 ^ w := by
  have h1 : ((ipart b a : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
    push_cast
    refine lt_of_le_of_lt ?_ h
    cases b
    · rw [ipart_false, Int.toNat_eq_max]
      exact max_le (neg_le_abs a) (abs_nonneg a)
    · rw [ipart_true, Int.toNat_eq_max]
      exact max_le (le_abs_self a) (abs_nonneg a)
  exact_mod_cast h1

theorem ipart_sub_ipart (a : ℤ) : ((ipart true a : ℕ) : ℤ) - (ipart false a : ℕ) = a := by
  rw [ipart_true, ipart_false]
  exact Int.toNat_sub_toNat_neg a

namespace IntSize
variable {a b : X → ℤ}

theorem mono (ha : IntSize S s a) (h : s ≤ t) : IntSize S t a := HasSize.mono ha h

theorem mono_source (ha : IntSize S s a) (h : S ≤ S') : IntSize S' s a := HasSize.mono_source ha h

theorem congr {a' : X → ℤ} (ha : IntSize S s a) (h : ∀ x, a' x = a x) : IntSize S s a' := by
  rwa [show a' = a from funext h]

theorem parts (ha : IntSize S s a) (b : Bool) : NatSize S s fun x => ipart b (a x) :=
  HasSize.wire ha fun i => (b, i)

theorem mk (h : NatSize S s fun x => ipart true (a x)) (h' : NatSize S t fun x => ipart false (a x)) :
    IntSize S (s + t) a := by
  refine HasSize.of_forall (HasSize.prod h h') ?_
  rintro ⟨_ | _, i⟩
  exacts [Or.inl ⟨.inr i, fun _ => rfl⟩, Or.inl ⟨.inl i, fun _ => rfl⟩]

/-- A natural number as an integer. -/
theorem of_nat {n : X → ℕ} (hn : NatSize S s n) : IntSize S s fun x => (n x : ℤ) := by
  refine (mk (hn.congr fun x => ?_) ((NatSize.const S 0).congr fun x => ?_)).mono (Nat.add_zero s).le
  · rw [ipart_true, Int.toNat_natCast]
  · rw [ipart_false]
    simp

theorem const (S : Source X) (c : ℤ) : IntSize S 0 fun _ => c := HasSize.const S _

/-- A change of the sign is free. -/
theorem neg (ha : IntSize S s a) : IntSize S s fun x => -a x := by
  refine HasSize.of_forall ha ?_
  rintro ⟨_ | _, i⟩
  · exact Or.inl ⟨(true, i), fun x => by simp⟩
  · exact Or.inl ⟨(false, i), fun x => by simp⟩

theorem ipart_tdiv (c : ℤ) (j : ℕ) (b : Bool) : ipart b (c.tdiv (2 ^ j)) = ipart b c / 2 ^ j := by
  have h2 : (0 : ℤ) ≤ 2 ^ j := by positivity
  have h3 (d : ℤ) : (d.tdiv (2 ^ j)).toNat = d.toNat / 2 ^ j := by
    rcases le_total 0 d with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have h4 : ((n : ℤ)).tdiv (2 ^ j) = ((n / 2 ^ j : ℕ) : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg h]
        push_cast
        rfl
      rw [h4, Int.toNat_natCast, Int.toNat_natCast]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
      have h4 : d = -(n : ℤ) := by omega
      have h5 : (0 : ℤ) ≤ (n : ℤ) / 2 ^ j := Int.ediv_nonneg (Int.natCast_nonneg n) h2
      rw [h4, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg n), Int.toNat_eq_zero.mpr
          (by omega),
        Int.toNat_eq_zero.mpr (by omega), Nat.zero_div]
  cases b
  · rw [ipart_false, ipart_false, ← Int.neg_tdiv, h3]
  · rw [ipart_true, ipart_true, h3]

/-- Division by a power of two, rounded towards zero, is free. -/
theorem tdiv_two_pow (ha : IntSize S s a) (j : ℕ) : IntSize S s fun x => (a x).tdiv (2 ^ j) := by
  refine HasSize.of_forall ha ?_
  rintro ⟨b, i⟩
  refine Or.inl ⟨(b, j + i), fun x => ?_⟩
  beta_reduce
  rw [ipart_tdiv, Nat.testBit_div_two_pow, Nat.add_comm]

theorem ipart_mul_nat (c : ℤ) (n : ℕ) (b : Bool) : ipart b (n * c) = n * ipart b c := by
  have h3 (d : ℤ) : ((n : ℤ) * d).toNat = n * d.toNat := by
    rcases le_total 0 d with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [Int.toNat_natCast, ← Nat.cast_mul, Int.toNat_natCast]
    · rw [Int.toNat_eq_zero.mpr h, Int.toNat_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Int.natCast_nonneg n) h),
        Nat.mul_zero]
  cases b
  · rw [ipart_false, ipart_false, ← mul_neg, h3]
  · rw [ipart_true, ipart_true, h3]

/-- Multiplication by a power of two is free. -/
theorem shiftLeft (ha : IntSize S s a) (j : ℕ) : IntSize S s fun x => 2 ^ j * a x := by
  have key (c : ℤ) (b : Bool) : ipart b (2 ^ j * c) = 2 ^ j * ipart b c := by
    have := ipart_mul_nat c (2 ^ j) b
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  refine HasSize.of_forall ha ?_
  rintro ⟨b, i⟩
  by_cases hi : j ≤ i
  · refine Or.inl ⟨(b, i - j), fun x => ?_⟩
    beta_reduce
    rw [key]
    simp [Nat.testBit_two_pow_mul, hi]
  · refine Or.inr ⟨false, fun x => ?_⟩
    beta_reduce
    rw [key]
    simp [Nat.testBit_two_pow_mul, hi]

/-- The difference of two natural numbers below `2^w`. -/
theorem of_sub {m n : X → ℕ} (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w)
    (hnw : ∀ x, n x < 2 ^ w) : IntSize S (s + t + 14 * w) fun x => (m x : ℤ) - n x := by
  have h1 : IntSize S (s + (t + (7 * w + 7 * w))) fun x => (m x : ℤ) - n x := by
    refine HasSize.share hm fun S₁ h₁ hm' => HasSize.share (hn.mono_source h₁) fun S₂ h₂ hn' => ?_
    have h2 := NatSize.sub (NatSize.mono_source hm' h₂) hn' hmw hnw
    have h3 := NatSize.sub hn' (NatSize.mono_source hm' h₂) hnw hmw
    refine HasSize.mono (mk (a := fun x => (m x : ℤ) - n x) (h2.congr fun x => ?_) (h3.congr fun x => ?_))
      (by omega)
    · rw [ipart_true, Int.toNat_sub]
    · rw [ipart_false, neg_sub, Int.toNat_sub]
  exact h1.mono (by omega)

/-- **Sums of products**, `∑ j ∈ A, a j * b j`, for factors with absolute values below `2^w`. -/
theorem sum_mul {a b : X → J → ℤ} (ha : IntsSize S s a) (hb : IntsSize S t b) (A : Finset J)
    (haw : ∀ x, ∀ j ∈ A, |a x j| < 2 ^ w) (hbw : ∀ x, ∀ j ∈ A, |b x j| < 2 ^ w) :
    IntSize S (s + t + 150 * ((#A + 1) ^ 2 * (w + 1) ^ 2)) fun x => ∑ j ∈ A, a x j * b x j := by
  classical
  rw [Nat.add_assoc]
  refine HasSize.share ha fun S₁ h₁ ha' => HasSize.share (HasSize.mono_source hb h₁) fun S₂ h₂ hb' => ?_
  replace ha' := HasSize.mono_source ha' h₂
  set W := 2 * w + #A + 1 with hW
  -- the four sums of products of parts
  let P : Bool → Bool → X → ℕ := fun c c' x => ∑ j ∈ A, ipart c (a x j) * ipart c' (b x j)
  have hP (c c' : Bool) (x : X) : P c c' x < 2 ^ (2 * w + #A) := by
    calc P c c' x ≤ ∑ j ∈ A, 2 ^ w * 2 ^ w := sum_le_sum fun j hj =>
          Nat.mul_le_mul (ipart_lt (haw x j hj) c).le (ipart_lt (hbw x j hj) c').le
      _ = #A * 2 ^ (2 * w) := by rw [Finset.sum_const, smul_eq_mul, two_mul, pow_add]
      _ < 2 ^ #A * 2 ^ (2 * w) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
      _ = 2 ^ (2 * w + #A) := by rw [← pow_add, Nat.add_comm]
  have hPs (c c' : Bool) : NatSize S₂ (#A * (11 * w ^ 2) + #A * (5 * W)) (P c c') := by
    have h1 := NatSize.sum (S := S₂) (w := W) (n := fun j x => ipart c (a x j) * ipart c' (b x j))
      (s := fun _ => 11 * w ^ 2) A (fun j hj => ?_) fun x => (hP c c' x).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · refine h1.mono (le_of_eq ?_)
      rw [Finset.sum_const, smul_eq_mul]
    · have h2 := NatSize.mul (S := S₂) (s := 0) (t := 0) (w := w) (v := w)
        (m := fun x => ipart c (a x j)) (n := fun x => ipart c' (b x j))
        (HasSize.wire ha' fun i => (j, c, i)) (HasSize.wire hb' fun i => (j, c', i))
        (fun x => ipart_lt (haw x j hj) c) fun x => ipart_lt (hbw x j hj) c'
      exact h2.mono (by ring_nf; exact le_rfl)
  have hPW (c c' : Bool) (x : X) : P c c' x < 2 ^ W :=
    (hP c c' x).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hadd (c c' d d' : Bool) (x : X) : P c c' x + P d d' x < 2 ^ W := by
    have h1 := hP c c' x
    have h2 := hP d d' x
    have h3 : 2 ^ W = 2 * 2 ^ (2 * w + #A) := by rw [hW, pow_succ, Nat.mul_comm]
    omega
  have hfinal := of_sub (w := W) ((hPs true true).add (hPs false false) (hPW _ _) (hPW _ _))
    ((hPs true false).add (hPs false true) (hPW _ _) (hPW _ _)) (hadd _ _ _ _) (hadd _ _ _ _)
  refine HasSize.mono (hfinal.congr fun x => ?_) ?_
  · have h1 (j : J) : a x j * b x j = ((ipart true (a x j) * ipart true (b x j) +
        ipart false (a x j) * ipart false (b x j) : ℕ) : ℤ) - ((ipart true (a x j) * ipart false (b x j) +
        ipart false (a x j) * ipart true (b x j) : ℕ) : ℤ) := by
      conv_lhs => rw [← ipart_sub_ipart (a x j), ← ipart_sub_ipart (b x j)]
      push_cast
      ring
    simp only [P]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum, ←
        Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => h1 j
  · rw [hW]
    nlinarith [Nat.zero_le (#A), Nat.zero_le w, Nat.zero_le (#A * w), Nat.zero_le (#A * #A), Nat.zero_le
        (w * w),
      Nat.zero_le (#A * w * w), Nat.zero_le (#A * #A * w), Nat.zero_le (#A * #A * w * w)]

end IntSize

namespace IntsSize
variable {a b : X → J → ℤ}

theorem mono (ha : IntsSize S s a) (h : s ≤ t) : IntsSize S t a := HasSize.mono ha h

theorem mono_source (ha : IntsSize S s a) (h : S ≤ S') : IntsSize S' s a := HasSize.mono_source ha h

theorem single (ha : IntsSize S s a) (j : J) : IntSize S s fun x => a x j := HasSize.wire ha fun k => (j, k)

theorem wire (ha : IntsSize S s a) (r : I → J) : IntsSize S s fun x i => a x (r i) :=
  HasSize.wire ha fun k : I × Bool × ℕ => (r k.1, k.2)

theorem of_forall [Fintype J] {s : J → ℕ} (h : ∀ j, IntSize S (s j) fun x => a x j) :
    IntsSize S (∑ j, s j) a := HasSize.pi (F := fun j x (k : Bool × ℕ) => (ipart k.1 (a x j)).testBit k.2) h

/-- Every member of the family is, up to the sign, a member of another family, or a constant. -/
theorem of_wires (ha : IntsSize S s a) {a' : X → I → ℤ}
    (h : ∀ i, (∃ j, ∀ x, a' x i = a x j) ∨ (∃ j, ∀ x, a' x i = -a x j) ∨ ∃ c, ∀ x, a' x i = c) :
    IntsSize S s a' := by
  refine HasSize.of_forall ha ?_
  rintro ⟨i, b, k⟩
  rcases h i with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨(j, b, k), fun x => by rw [hj]⟩
  · refine Or.inl ⟨(j, !b, k), fun x => ?_⟩
    beta_reduce
    rw [hj]
    cases b <;> simp
  · exact Or.inr ⟨(ipart b c).testBit k, fun x => by rw [hc]⟩

/-- Division of all members by a power of two, rounded towards zero, is free. -/
theorem tdiv_two_pow (ha : IntsSize S s a) (n : ℕ) : IntsSize S s fun x j => (a x j).tdiv (2 ^ n) := by
  refine HasSize.of_forall ha ?_
  rintro ⟨j, b, i⟩
  refine Or.inl ⟨(j, b, n + i), fun x => ?_⟩
  beta_reduce
  rw [IntSize.ipart_tdiv, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Multiplication of all members by a power of two is free. -/
theorem shiftLeft (ha : IntsSize S s a) (n : ℕ) : IntsSize S s fun x j => 2 ^ n * a x j := by
  have key (c : ℤ) (b : Bool) : ipart b (2 ^ n * c) = 2 ^ n * ipart b c := by
    have := IntSize.ipart_mul_nat c (2 ^ n) b
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  refine HasSize.of_forall ha ?_
  rintro ⟨j, b, i⟩
  by_cases hi : n ≤ i
  · refine Or.inl ⟨(j, b, i - n), fun x => ?_⟩
    beta_reduce
    rw [key]
    simp [Nat.testBit_two_pow_mul, hi]
  · refine Or.inr ⟨false, fun x => ?_⟩
    beta_reduce
    rw [key]
    simp [Nat.testBit_two_pow_mul, hi]

end IntsSize

/-- The error of a division by `2^n`, rounded towards zero. -/
theorem abs_div_sub_tdiv_le (m : ℤ) (n : ℕ) : |(m : ℝ) / 2 ^ n - (m.tdiv (2 ^ n) : ℤ)| ≤ 1 := by
  have h0 : (0 : ℤ) < 2 ^ n := by positivity
  have h1 := Int.mul_tdiv_add_tmod m (2 ^ n)
  have h2 : |m.tmod (2 ^ n)| < 2 ^ n := by
    rw [Int.abs_eq_natAbs, Int.natAbs_tmod]
    have h3 : (m.natAbs % (2 ^ n : ℤ).natAbs) < (2 ^ n : ℤ).natAbs := Nat.mod_lt _ (by simp)
    have h4 : (((2 ^ n : ℤ).natAbs : ℕ) : ℤ) = 2 ^ n := by simp
    rw [← h4]
    exact_mod_cast h3
  have h3 : (m : ℝ) / 2 ^ n - (m.tdiv (2 ^ n) : ℤ) = (m.tmod (2 ^ n) : ℤ) / 2 ^ n := by
    have h4 : (m : ℝ) = 2 ^ n * (m.tdiv (2 ^ n) : ℤ) + (m.tmod (2 ^ n) : ℤ) := by exact_mod_cast h1.symm
    have h5 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [h4, add_div, mul_div_cancel_left₀ _ h5]
    ring
  rw [h3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_one (by positivity)]
  exact_mod_cast h2.le

/-! ### More operations on integers -/

namespace IntSize
variable {a b : X → ℤ}

/-- The absolute value. -/
theorem natAbs (ha : IntSize S s a) (hw : ∀ x, |a x| < 2 ^ w) : NatSize S (s + 5 * w) fun x =>
    (a x).natAbs := by
  refine HasSize.share ha fun S₁ _ ha' => ?_
  have h := NatSize.add (S := S₁) (IntSize.parts ha' true) (IntSize.parts ha' false)
      (fun x => ipart_lt (hw x) _)
    fun x => ipart_lt (hw x) _
  refine HasSize.mono (h.congr fun x => ?_) (by omega)
  rw [ipart_true, ipart_false]
  omega

/-- The test `0 < a`. -/
theorem pos (ha : IntSize S s a) (hw : ∀ x, |a x| < 2 ^ w) : BitSize S (s + w) fun x => decide (0 < a x) := by
  have h := BitSize.exists_mem (range w) (fun _ b => b) (IntSize.parts ha true)
  refine (h.congr fun x => ?_).mono (by simp)
  refine decide_eq_decide.mpr ⟨fun h1 => ?_, fun ⟨i, _, hi⟩ => ?_⟩
  · by_contra h2
    push Not at h2
    have h3 : ipart true (a x) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.zero_testBit]
      by_cases hi : i < w
      · simpa using h2 i (mem_range.mpr hi)
      · exact testBit_eq_false_of_lt (ipart_lt (hw x) _) (not_lt.mp hi)
    rw [ipart_true] at h3
    omega
  · by_contra h2
    have h3 : ipart true (a x) = 0 := by
      rw [ipart_true]
      omega
    beta_reduce at hi
    rw [h3, Nat.zero_testBit] at hi
    exact absurd hi (by simp)

theorem toNat_tdiv_of_pos (N : ℕ) {a : ℤ} (h : 0 < a) : ((N : ℤ).tdiv a).toNat = N / a.natAbs := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_div, Int.toNat_natCast,
      Int.natAbs_natCast]

theorem toNat_tdiv_of_neg (N : ℕ) {a : ℤ} (h : a < 0) : ((N : ℤ).tdiv a).toNat = 0 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h.le)
  have h1 : a = -(k : ℤ) := by omega
  have h2 : (0 : ℤ) ≤ (N : ℤ).tdiv k := Int.tdiv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [h1, Int.tdiv_neg]
  omega

theorem toNat_neg_tdiv_of_neg (N : ℕ) {a : ℤ} (h : a < 0) : (-(N : ℤ).tdiv a).toNat = N / a.natAbs := by
  rw [← Int.tdiv_neg, toNat_tdiv_of_pos N (neg_pos.mpr h), Int.natAbs_neg]

theorem toNat_neg_tdiv_of_pos (N : ℕ) {a : ℤ} (h : 0 < a) : (-(N : ℤ).tdiv a).toNat = 0 := by
  rw [← Int.tdiv_neg, toNat_tdiv_of_neg N (neg_lt_zero.mpr h)]

/-- Division of a constant natural number by a nonzero integer, rounded towards zero. -/
theorem const_tdiv (ha : IntSize S s a) (hw : ∀ x, |a x| < 2 ^ w) (h0 : ∀ x, a x ≠ 0) {N : ℕ} (hN : N < 2 ^ v)
    :
    IntSize S (s + (7 * w + v * (14 * (w + 1)) + 2 * v)) fun x => (N : ℤ).tdiv (a x) := by
  refine HasSize.share ha fun S₁ _ ha' => ?_
  have hd := (NatSize.const S₁ N).div (IntSize.natAbs ha' hw) (fun _ => hN) (v := w) (fun x => by
    have h1 := hw x
    rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1) fun x => Int.natAbs_pos.mpr (h0 x)
  have hdw (x : X) : N / (a x).natAbs < 2 ^ v := (Nat.div_le_self _ _).trans_lt hN
  have h1 : IntSize S₁ (0 + (0 + 5 * w) + v * (14 * (w + 1)) + (0 + w + 0 + v + (0 + w + 0 + v)))
      fun x => (N : ℤ).tdiv (a x) := by
    refine HasSize.share hd fun S₂ h₂ hd' => ?_
    have h3 := NatSize.ite_zero ((IntSize.pos ha' hw).mono_source h₂) hd' hdw
    have h4 := NatSize.ite_zero ((IntSize.pos (IntSize.neg ha')
        (fun x => by rw [abs_neg]; exact hw x)).mono_source h₂)
      hd' hdw
    refine HasSize.mono (IntSize.mk (a := fun x => (N : ℤ).tdiv (a x)) (h3.congr fun x => ?_)
      (h4.congr fun x => ?_)) le_rfl
    · rw [ipart_true]
      rcases lt_or_gt_of_ne (h0 x) with h5 | h5
      · rw [if_neg (by simpa using h5.le), toNat_tdiv_of_neg N h5]
      · rw [if_pos (by simpa using h5), toNat_tdiv_of_pos N h5]
    · rw [ipart_false]
      rcases lt_or_gt_of_ne (h0 x) with h5 | h5
      · rw [if_pos (by simpa using h5), toNat_neg_tdiv_of_neg N h5]
      · rw [if_neg (by simpa using h5.le), toNat_neg_tdiv_of_pos N h5]
  exact HasSize.mono h1 (by omega)

/-- **The offset format.** The number `a + 2^w`, for `|a| < 2^w`. -/
theorem offset (ha : IntSize S s a) (hw : ∀ x, |a x| < 2 ^ w) :
    NatSize S (s + 12 * (w + 1)) fun x => (a x + 2 ^ w).toNat := by
  refine HasSize.share ha fun S₁ _ ha' => ?_
  have h2 (n : ℕ) (hn : n < 2 ^ w) : n < 2 ^ (w + 1) := hn.trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h := NatSize.sub (S := S₁) (w := w + 1) (NatSize.add (IntSize.parts ha' true)
      (NatSize.const S₁ (2 ^ w))
    (w := w + 1) (fun x => h2 _ (ipart_lt (hw x) _)) fun _ => Nat.pow_lt_pow_right (by norm_num) (by omega))
    (IntSize.parts ha' false) (fun x => by have := ipart_lt (hw x) true; rw [pow_succ]; omega)
    fun x => h2 _ (ipart_lt (hw x) _)
  refine HasSize.mono (h.congr fun x => ?_) (by omega)
  have h3 := ipart_sub_ipart (a x)
  have h4 := ipart_lt (hw x) false
  have h5 : a x + 2 ^ w = ((ipart true (a x) + 2 ^ w - ipart false (a x) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  rw [h5, Int.toNat_natCast]

end IntSize

end LocalExpectations
