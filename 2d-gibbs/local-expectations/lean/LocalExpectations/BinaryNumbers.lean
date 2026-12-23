import LocalExpectations.Circuits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt

/-!
# Binary numbers

`NatSize S s n` says that the binary digits of the natural number `n x` can be computed from the source `S`
at the cost `s`. All digits of the number are meant. If `n x < 2^w` for all `x`, then the digits from the
position `w` on are zero, and these are free. So the width of a number is not a part of the definition. It is
a hypothesis of the rules for arithmetic, where it determines the cost.

* Free: constants, `shiftRight` (division by `2^j`), `shiftLeft`, `mod` (modulo `2^j`), `append`, `consBit`.
* Linear cost in the width: `add`, `sub` (truncated at zero), `le`, `lt`, `eq`, `min`, `max`, `ite`, `sum`.
* Quadratic cost: `mul`, `div` and `modNat` (long division), and for each factor `prod`, `pow`.
* `sqrt` (rounded down) has cubic cost.

The proofs use the binary digits of Mathlib, `Nat.testBit`.
-/

noncomputable section
open Finset

namespace LocalExpectations
open Source
variable {X κ κ' J : Type*} {S S' : Source X} {s t r w v : ℕ} {F : X → κ → Bool} {G : X → κ' → Bool}
  {g h c : X → Bool} {m n : X → ℕ}

/-- **Binary numbers.** The binary digits of the number `n x` can be computed at the cost `s`. -/
def NatSize (S : Source X) (s : ℕ) (n : X → ℕ) : Prop := HasSize S s fun x i => (n x).testBit i

/-- The digits of a number below `2^w` vanish from the position `w` on. -/
theorem testBit_eq_false_of_lt {a w i : ℕ} (h : a < 2 ^ w) (hi : w ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hi))

namespace NatSize

theorem mono (hn : NatSize S s n) (h : s ≤ t) : NatSize S t n := HasSize.mono hn h

theorem mono_source (hn : NatSize S s n) (h : S ≤ S') : NatSize S' s n := HasSize.mono_source hn h

theorem congr {n' : X → ℕ} (hn : NatSize S s n) (h : ∀ x, n' x = n x) : NatSize S s n' := by
  rwa [show n' = n from funext h]

theorem const (S : Source X) (a : ℕ) : NatSize S 0 fun _ => a := HasSize.const S fun i => a.testBit i

theorem bit (hn : NatSize S s n) (i : ℕ) : BitSize S s fun x => (n x).testBit i := HasSize.bit hn i

/-- A number below `2^w`, digit by digit. -/
theorem of_digits {s : ℕ → ℕ} (hw : ∀ x, n x < 2 ^ w)
    (h : ∀ i < w, BitSize S (s i) fun x => (n x).testBit i) : NatSize S (∑ i ∈ range w, s i) n :=
  HasSize.of_finset (range w) (fun i hi => h i (mem_range.mp hi)) fun i hi => by
    have h1 : (fun x => (n x).testBit i) = fun _ => false :=
      funext fun x => testBit_eq_false_of_lt (hw x) (not_lt.mp fun h => hi (mem_range.mpr h))
    rw [h1]
    exact S.const_mem_wire false

/-- Sharing of a number. -/
theorem share {F : X → κ → Bool} (hn : NatSize S s n) (h : ∀ S', S ≤ S' → NatSize S' 0 n → HasSize S' t F) :
    HasSize S (s + t) F := HasSize.share hn h

theorem shareNat {m : X → ℕ} (hn : NatSize S s n) (h : ∀ S', S ≤ S' → NatSize S' 0 n → NatSize S' t m) :
    NatSize S (s + t) m := HasSize.share hn h

theorem shareBit (hn : NatSize S s n) (h : ∀ S', S ≤ S' → NatSize S' 0 n → BitSize S' t g) :
    BitSize S (s + t) g := HasSize.bitShare hn h

/-- One bit as a number. -/
theorem of_bit (hg : BitSize S s g) : NatSize S s fun x => (g x).toNat := by
  refine HasSize.of_forall (F := fun x (_ : Unit) => g x) (hg.subset ?_) fun i => ?_
  · rintro _ ⟨_, rfl⟩
    rfl
  · rcases i with _ | i
    · refine Or.inl ⟨(), fun x => ?_⟩
      rcases h : g x <;> simp [h]
    · refine Or.inr ⟨false, fun x => ?_⟩
      rcases h : g x <;> simp [h, Nat.testBit_succ]

/-- Division by a power of two is free. -/
theorem shiftRight (hn : NatSize S s n) (j : ℕ) : NatSize S s fun x => n x / 2 ^ j :=
  HasSize.of_forall hn fun i => Or.inl ⟨j + i, fun x => by rw [Nat.testBit_div_two_pow, Nat.add_comm]⟩

/-- Multiplication by a power of two is free. -/
theorem shiftLeft (hn : NatSize S s n) (j : ℕ) : NatSize S s fun x => 2 ^ j * n x :=
  HasSize.of_forall hn fun i => by
    by_cases hi : j ≤ i
    · exact Or.inl ⟨i - j, fun x => by simp [Nat.testBit_two_pow_mul, hi]⟩
    · exact Or.inr ⟨false, fun x => by simp [Nat.testBit_two_pow_mul, hi]⟩

/-- The remainder modulo a power of two is free. -/
theorem mod (hn : NatSize S s n) (j : ℕ) : NatSize S s fun x => n x % 2 ^ j :=
  HasSize.of_forall hn fun i => by
    by_cases hi : i < j
    · exact Or.inl ⟨i, fun x => by simp [Nat.testBit_mod_two_pow, hi]⟩
    · exact Or.inr ⟨false, fun x => by simp [Nat.testBit_mod_two_pow, hi]⟩

/-- Putting two numbers one after the other is free. -/
theorem append (hn : NatSize S s n) (hm : NatSize S t m) (hw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + t) fun x => n x + 2 ^ w * m x := by
  refine HasSize.of_forall (hn.prod hm) fun i => ?_
  by_cases hi : i < w
  · exact Or.inl ⟨.inl i, fun x => by
      simp [Nat.add_comm (n x), Nat.testBit_two_pow_mul_add _ (hw x), hi]⟩
  · exact Or.inl ⟨.inr (i - w), fun x => by
      simp [Nat.add_comm (n x), Nat.testBit_two_pow_mul_add _ (hw x), hi]⟩

/-- Selection of a number below `2^w`. -/
theorem ite (hc : BitSize S r c) (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w)
    (hnw : ∀ x, n x < 2 ^ w) : NatSize S (r + s + t + 3 * w) fun x => if c x then m x else n x := by
  have h1 : NatSize S (r + (s + (t + 3 * w))) fun x => if c x then m x else n x := by
    refine hc.share fun S₁ h₁ hc' => (hm.mono_source h₁).share fun S₂ h₂ hm' =>
      (hn.mono_source (le_trans' h₁ h₂)).share fun S₃ h₃ hn' => ?_
    have h2 := of_digits (S := S₃) (w := w) (n := fun x => if c x then m x else n x) (s := fun _ => 3)
      (fun x => by beta_reduce; split_ifs; exacts [hmw x, hnw x]) fun i _ => by
        refine (((BitSize.of_mem (wire_subset (le_trans' h₂ h₃) hc')).ite ((hm'.mono_source h₃).bit i)
          (hn'.bit i)).congr fun x => ?_).mono (by simp)
        beta_reduce
        split_ifs <;> rfl
    refine HasSize.mono h2 (le_of_eq ?_)
    simp [Nat.mul_comm]
  exact h1.mono (by omega)

/-- A number below `2^w`, or zero. -/
theorem ite_zero (hc : BitSize S r c) (hn : NatSize S t n) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (r + t + w) fun x => if c x then n x else 0 := by
  have h1 : NatSize S (r + (t + w)) fun x => if c x then n x else 0 := by
    refine hc.share fun S₁ h₁ hc' => (hn.mono_source h₁).share fun S₂ h₂ hn' => ?_
    have h2 := of_digits (S := S₂) (w := w) (n := fun x => if c x then n x else 0) (s := fun _ => 1)
      (fun x => by beta_reduce; split_ifs; exacts [hnw x, Nat.two_pow_pos w]) fun i _ => by
        refine (((BitSize.of_mem (wire_subset h₂ hc')).gate (fun a b => a && b) (hn'.bit i)).congr
          fun x => ?_).mono (by simp)
        by_cases hc : c x <;> simp [hc]
    refine HasSize.mono h2 (le_of_eq ?_)
    simp
  exact h1.mono (by omega)

end NatSize

/-! ### Addition -/

/-- The carry at the position `i` in the sum `a + b + e`. -/
def carry (a b e i : ℕ) : Bool := decide (2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + e)

theorem testBit_add_carry (a b i : ℕ) {e : ℕ} (he : e ≤ 1) :
    (a + b + e).testBit i = ((a.testBit i ^^ b.testBit i) ^^ carry a b e i) := by
  have hP : 0 < 2 ^ i := Nat.two_pow_pos i
  have ha := Nat.div_add_mod a (2 ^ i)
  have hb := Nat.div_add_mod b (2 ^ i)
  have ha' := Nat.mod_lt a hP
  have hb' := Nat.mod_lt b hP
  have h1 : (a + b + e) / 2 ^ i = a / 2 ^ i + b / 2 ^ i + (carry a b e i).toNat := by
    unfold carry
    by_cases h : 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + e
    · rw [decide_eq_true h, Bool.toNat_true]
      refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith
    · rw [decide_eq_false h, Bool.toNat_false]
      rw [not_le] at h
      refine Nat.div_eq_of_lt_le ?_ ?_ <;> nlinarith [Nat.zero_le (a % 2 ^ i), Nat.zero_le (b % 2 ^ i)]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    h1]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h3 | h3 <;>
  cases carry a b e i <;> simp [Nat.add_mod, h2, h3]

theorem carry_zero (a b : ℕ) {e : ℕ} (he : e ≤ 1) : carry a b e 0 = decide (e = 1) := by
  unfold carry
  rw [pow_zero, Nat.mod_one, Nat.mod_one]
  congr 1
  exact propext (by omega)

theorem carry_succ (a b i : ℕ) {e : ℕ} (he : e ≤ 1) : carry a b e (i + 1) =
    ((a.testBit i && b.testBit i) || ((a.testBit i ^^ b.testBit i) && carry a b e i)) := by
  have hP : 0 < 2 ^ i := Nat.two_pow_pos i
  have ha' := Nat.mod_lt a hP
  have hb' := Nat.mod_lt b hP
  unfold carry
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h3 | h3 <;> rw [h2, h3] <;> simp <;> omega

namespace NatSize

/-- The state of an adder: the carry, and the lower digits of the sum. -/
theorem add_state {e : ℕ} (he : e ≤ 1) (hm : NatSize S 0 m) (hn : NatSize S 0 n) (i : ℕ) :
    HasSize S (5 * i) fun x (o : Option ℕ) => o.elim (carry (m x) (n x) e i)
      fun j => ((m x + n x + e) % 2 ^ i).testBit j := by
  have h := HasSize.loop (S := S) (s := 0) (c := fun _ => 5)
    (St := fun i x (o : Option ℕ) => o.elim (carry (m x) (n x) e i)
      fun j => ((m x + n x + e) % 2 ^ i).testBit j) (HasSize.of_mem ?_) i ?_
  · refine h.mono (le_of_eq ?_)
    simp [Nat.mul_comm]
  · rintro (_ | j)
    · have h1 : (fun x => carry (m x) (n x) e 0) = fun _ => decide (e = 1) :=
        funext fun x => carry_zero _ _ he
      simp only [Option.elim_none]
      rw [h1]
      exact S.const_mem_wire _
    · simp only [Option.elim_some, pow_zero, Nat.mod_one, Nat.zero_testBit]
      exact S.const_mem_wire false
  · intro i _ S' hS hSt
    have hc := hSt.bit none
    have hmi := (hm.mono_source hS).bit i
    have hni := (hn.mono_source hS).bit i
    have hxor := hmi.gate (fun a b => a ^^ b) hni
    refine (hxor.share (t := 4) fun S₁ h₁ hx => ?_)
    have hc' := hc.mono_source h₁
    have hx' := BitSize.of_mem hx
    have hsum := hx'.gate (fun a b => a ^^ b) hc'
    have hcar := ((hmi.mono_source h₁).gate (fun a b => a && b) (hni.mono_source h₁)).gate
      (fun a b => a || b) (hx'.gate (fun a b => a && b) hc')
    have hA := HasSize.of_finset (S := S₁) (s := fun o : Option ℕ => o.elim 3 fun _ => 1) {none, some i}
      (F := fun x (o : Option ℕ) => o.elim (carry (m x) (n x) e (i + 1))
        fun j => ((m x + n x + e) % 2 ^ (i + 1)).testBit j) ?_ ?_
    · refine hA.mono (le_of_eq ?_)
      rw [Finset.sum_pair (by simp)]
      rfl
    · intro o ho
      rcases Finset.mem_insert.mp ho with rfl | ho
      · exact hcar.congr fun x => carry_succ _ _ _ he
      · rw [Finset.mem_singleton.mp ho]
        refine hsum.congr fun x => ?_
        simp only [Option.elim_some]
        rw [Nat.testBit_mod_two_pow, testBit_add_carry _ _ _ he]
        simp
    · rintro (_ | j) hj
      · exact absurd (Finset.mem_insert_self _ _) hj
      · have hji : j ≠ i := fun h => hj (by simp [h])
        simp only [Option.elim_some]
        by_cases hlt : j < i
        · have h2 := wire_subset h₁ (hSt.mem_wire (some j))
          convert h2 using 2 with x
          simp [Nat.testBit_mod_two_pow, hlt, hlt.trans (Nat.lt_succ_self i)]
        · have h2 : (fun x => ((m x + n x + e) % 2 ^ (i + 1)).testBit j) = fun _ => false := by
            funext x
            have : ¬ j < i + 1 := by omega
            simp [Nat.testBit_mod_two_pow, this]
          rw [h2]
          exact S₁.const_mem_wire false

/-- **Addition with a carry** of two numbers below `2^w`. -/
theorem add_carry {e : ℕ} (he : e ≤ 1) (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w)
    (hnw : ∀ x, n x < 2 ^ w) : NatSize S (s + t + 5 * w) fun x => m x + n x + e := by
  rw [Nat.add_assoc]
  refine hm.shareNat fun S₁ h₁ hm' => (hn.mono_source h₁).shareNat fun S₂ h₂ hn' => ?_
  have h := add_state he (hm'.mono_source h₂) hn' w
  refine h.of_forall fun i => ?_
  rcases lt_trichotomy i w with hi | rfl | hi
  · exact Or.inl ⟨some i, fun x => by simp [Nat.testBit_mod_two_pow, hi]⟩
  · refine Or.inl ⟨none, fun x => ?_⟩
    simp only [Option.elim_none]
    rw [testBit_add_carry _ _ _ he, Nat.testBit_lt_two_pow (hmw x), Nat.testBit_lt_two_pow (hnw x)]
    simp
  · refine Or.inr ⟨false, fun x => Nat.testBit_lt_two_pow ?_⟩
    have h1 : 2 ^ (w + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have h2 := hmw x
    have h3 := hnw x
    rw [pow_succ] at h1
    beta_reduce
    omega

/-- **Addition** of two numbers below `2^w` costs `5 w` gates. -/
theorem add (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + t + 5 * w) fun x => m x + n x :=
  (add_carry (Nat.zero_le 1) hm hn hmw hnw).congr fun _ => rfl

/-- The complement of a number below `2^w`. -/
theorem compl (hn : NatSize S s n) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + w) fun x => 2 ^ w - (n x + 1) := by
  refine hn.shareNat fun S₁ _ hn' => ?_
  have h2 := of_digits (S := S₁) (w := w) (n := fun x => 2 ^ w - (n x + 1)) (s := fun _ => 1)
    (fun x => by have := hnw x; beta_reduce; omega) fun i hi => by
      refine ((hn'.bit i).not.congr fun x => ?_).mono (by simp)
      simp [Nat.testBit_two_pow_sub_succ (hnw x), hi]
  refine HasSize.mono h2 (le_of_eq ?_)
  simp

/-- **Comparison** of two numbers below `2^w`. -/
theorem le (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    BitSize S (s + t + 6 * w) fun x => decide (m x ≤ n x) := by
  have h := (add_carry le_rfl hn (hm.compl hmw) hnw (fun x => by have := hmw x; omega)).bit w
  refine (h.congr fun x => ?_).mono (by omega)
  have h1 := hmw x
  have h2 := hnw x
  by_cases h3 : m x ≤ n x
  · have h4 : n x + (2 ^ w - (m x + 1)) + 1 = 2 ^ w + (n x - m x) := by omega
    rw [h4, decide_eq_true h3, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
    rfl
  · rw [decide_eq_false h3, Nat.testBit_lt_two_pow (by omega)]

theorem lt (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    BitSize S (s + t + 6 * w + 1) fun x => decide (m x < n x) :=
  ((hn.le hm hnw hmw).not.congr fun x => by rw [← decide_not]; exact decide_eq_decide.mpr not_le.symm).mono
    (by omega)

/-- **Subtraction** of two numbers below `2^w`, with the value zero if the result would be negative. -/
theorem sub (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + t + 7 * w) fun x => m x - n x := by
  have h := add_carry le_rfl hm (hn.compl hnw) hmw (fun x => by have := hnw x; omega)
  have h' : NatSize S (s + (t + w) + 5 * w + w) fun x => m x - n x := by
    refine h.shareNat fun S₁ _ hs => ?_
    have h1 := ite_zero (hs.bit w) (hs.mod w) (w := w) fun x => Nat.mod_lt _ (Nat.two_pow_pos w)
    refine (h1.congr fun x => ?_).mono (by omega)
    have h2 := hmw x
    have h3 := hnw x
    by_cases h4 : n x ≤ m x
    · have h5 : m x + (2 ^ w - (n x + 1)) + 1 = 2 ^ w + (m x - n x) := by omega
      have h6 : m x - n x < 2 ^ w := by omega
      rw [h5, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h6, Nat.add_mod_left, Nat.mod_eq_of_lt h6]
      rfl
    · have h5 : m x + (2 ^ w - (n x + 1)) + 1 < 2 ^ w := by omega
      rw [Nat.testBit_lt_two_pow h5]
      simp only [Bool.false_eq_true, if_false]
      omega
  exact h'.mono (by omega)

/-- **Equality** of two numbers below `2^w`. -/
theorem eq (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    BitSize S (s + t + 2 * w) fun x => decide (m x = n x) := by
  rw [Nat.add_assoc]
  refine hm.shareBit fun S₁ h₁ hm' => (hn.mono_source h₁).shareBit fun S₂ h₂ hn' => ?_
  have h2 := HasSize.of_finset (S := S₂) (s := fun _ => 1) (range w)
    (F := fun x i => (m x).testBit i ^^ (n x).testBit i)
    (fun i _ => (((hm'.mono_source h₂).bit i).gate (fun a b => a ^^ b) (hn'.bit i)).mono (by simp))
    fun i hi => by
      have h3 : (fun x => (m x).testBit i ^^ (n x).testBit i) = fun _ => false := funext fun x => by
        have h4 := not_lt.mp fun h => hi (mem_range.mpr h)
        rw [testBit_eq_false_of_lt (hmw x) h4, testBit_eq_false_of_lt (hnw x) h4]
        rfl
      rw [h3]
      exact S₂.const_mem_wire false
  have h3 := BitSize.forall_mem (range w) (fun _ b => !b) h2
  refine (h3.congr fun x => ?_).mono (by simp; omega)
  congr 1
  refine propext ⟨fun h i _ => by simp [h], fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  by_cases hi : i < w
  · have := h i (mem_range.mpr hi)
    simpa using this
  · rw [testBit_eq_false_of_lt (hmw x) (not_lt.mp hi), testBit_eq_false_of_lt (hnw x) (not_lt.mp hi)]

end NatSize

namespace NatSize

/-- **Loops** with one number as the state. -/
theorem loop {a : ℕ → X → ℕ} {c : ℕ → ℕ} (h0 : NatSize S s (a 0)) (N : ℕ)
    (h : ∀ i < N, ∀ S', S ≤ S' → NatSize S' 0 (a i) → NatSize S' (c i) (a (i + 1))) :
    NatSize S (s + ∑ i ∈ range N, c i) (a N) :=
  HasSize.loop (St := fun i x j => (a i x).testBit j) h0 N h

/-- A new lowest digit is free. -/
theorem consBit (hg : BitSize S s g) (hn : NatSize S t n) :
    NatSize S (s + t) fun x => (g x).toNat + 2 * n x :=
  (append (w := 1) (of_bit hg) hn fun x => by cases g x <;> simp).congr fun x => by simp

theorem min (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + t + 9 * w) fun x => Min.min (m x) (n x) := by
  rw [Nat.add_assoc]
  refine hm.shareNat fun S₁ h₁ hm' => (hn.mono_source h₁).shareNat fun S₂ h₂ hn' => ?_
  have h1 := ite ((hm'.mono_source h₂).le hn' hmw hnw) (hm'.mono_source h₂) hn' hmw hnw
  refine (h1.congr fun x => ?_).mono (by omega)
  by_cases h : m x ≤ n x <;> simp [h, le_of_not_ge]

theorem max (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnw : ∀ x, n x < 2 ^ w) :
    NatSize S (s + t + 9 * w) fun x => Max.max (m x) (n x) := by
  rw [Nat.add_assoc]
  refine hm.shareNat fun S₁ h₁ hm' => (hn.mono_source h₁).shareNat fun S₂ h₂ hn' => ?_
  have h1 := ite ((hm'.mono_source h₂).le hn' hmw hnw) hn' (hm'.mono_source h₂) hnw hmw
  refine (h1.congr fun x => ?_).mono (by omega)
  by_cases h : m x ≤ n x <;> simp [h, le_of_not_ge]

/-- **Finite sums**, if the sum is below `2^w`. -/
theorem sum {n : J → X → ℕ} {s : J → ℕ} (A : Finset J) (h : ∀ j ∈ A, NatSize S (s j) (n j))
    (hw : ∀ x, ∑ j ∈ A, n j x < 2 ^ w) :
    NatSize S (∑ j ∈ A, s j + #A * (5 * w)) fun x => ∑ j ∈ A, n j x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using const S 0
  | insert a A ha ih =>
    have h1 (x : X) : n a x + ∑ j ∈ A, n j x < 2 ^ w := by
      have h2 := hw x
      rwa [Finset.sum_insert ha] at h2
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj)) fun x => (Nat.le_add_left _ _).trans_lt (h1 x)
    have h3 := (h a (mem_insert_self a A)).add h2 (fun x => (Nat.le_add_right _ _).trans_lt (h1 x))
      fun x => (Nat.le_add_left _ _).trans_lt (h1 x)
    refine (h3.congr fun x => by rw [Finset.sum_insert ha]).mono (le_of_eq ?_)
    rw [Finset.sum_insert ha, card_insert_of_notMem ha]
    ring

/-- **Multiplication** of a number below `2^w` with a number below `2^v`. -/
theorem mul (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnv : ∀ x, n x < 2 ^ v) :
    NatSize S (s + t + w * (5 * w + 6 * v)) fun x => m x * n x := by
  rw [Nat.add_assoc]
  refine hm.shareNat fun S₁ h₁ hm' => (hn.mono_source h₁).shareNat fun S₂ h₂ hn' => ?_
  replace hm' := hm'.mono_source h₂
  have h := loop (S := S₂) (s := 0) (a := fun i x => m x % 2 ^ i * n x) (c := fun _ => 5 * w + 6 * v)
    ((const S₂ 0).congr fun x => by simp [Nat.mod_one]) w fun i hi S₃ h₃ ha => by
      have h1 := (ite_zero ((hm'.mono_source h₃).bit i) (hn'.mono_source h₃) hnv).shiftLeft i
      have h2 := ha.add h1 (w := w + v) (fun x => ?_) (fun x => ?_)
      · refine (h2.congr fun x => ?_).mono (by beta_reduce; omega)
        beta_reduce
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (m x / 2 ^ i) with h3 | h3 <;> rw [h3]
        · simp
        · simp only [decide_true, if_true, Nat.mul_one]
          ring
      · rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le ((Nat.mod_le _ _).trans_lt (hmw x)) (hnv x).le (Nat.two_pow_pos v)
      · have h3 : (if (m x).testBit i then n x else 0) < 2 ^ v := by
          split_ifs
          exacts [hnv x, Nat.two_pow_pos v]
        calc _ < 2 ^ i * 2 ^ v := Nat.mul_lt_mul_of_pos_left h3 (Nat.two_pow_pos i)
          _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine (h.congr fun x => by beta_reduce; rw [Nat.mod_eq_of_lt (hmw x)]).mono (le_of_eq ?_)
  simp

/-- **Finite products**, if every partial product is below `2^w`. -/
theorem prod {n : J → X → ℕ} {s : J → ℕ} (A : Finset J) (h : ∀ j ∈ A, NatSize S (s j) (n j))
    (hw : ∀ B ⊆ A, ∀ x, ∏ j ∈ B, n j x < 2 ^ w) :
    NatSize S (∑ j ∈ A, s j + #A * (11 * w ^ 2)) fun x => ∏ j ∈ A, n j x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using const S 1
  | insert a A ha ih =>
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj)) fun B hB => hw B (hB.trans (subset_insert a A))
    have h3 := (h a (mem_insert_self a A)).mul h2 (w := w) (v := w)
      (fun x => by simpa using hw {a} (singleton_subset_iff.mpr (mem_insert_self a A)) x)
      (hw A (subset_insert a A))
    refine (h3.congr fun x => by rw [Finset.prod_insert ha]).mono (le_of_eq ?_)
    rw [Finset.sum_insert ha, card_insert_of_notMem ha]
    ring

/-- **Powers.** -/
theorem pow (hn : NatSize S s n) (k : ℕ) (hw : ∀ i ≤ k, ∀ x, n x ^ i < 2 ^ w) :
    NatSize S (s + k * (11 * w ^ 2)) fun x => n x ^ k := by
  refine hn.shareNat fun S₁ _ hn' => ?_
  have h1 := prod (range k) (n := fun _ => n) (s := fun _ => 0) (fun _ _ => hn') (w := w) fun B hB x => by
    rw [Finset.prod_const]
    exact hw _ (by simpa using card_le_card hB) x
  refine (h1.congr fun x => by simp).mono (le_of_eq (by simp))

theorem divMod_step (M : ℕ) {b n : ℕ} (hn : 0 < n) (hb : b ≤ 1) :
    (b + 2 * M) / n = (decide (n ≤ b + 2 * (M % n))).toNat + 2 * (M / n) ∧
      (b + 2 * M) % n = b + 2 * (M % n) - if decide (n ≤ b + 2 * (M % n)) then n else 0 := by
  have h2 := Nat.div_add_mod M n
  have h3 := Nat.mod_lt M hn
  generalize M / n = q at *
  generalize M % n = ρ at *
  rw [Nat.div_mod_unique hn]
  by_cases h6 : n ≤ b + 2 * ρ
  · rw [decide_eq_true h6]
    simp only [Bool.toNat_true, if_true]
    constructor
    · rw [← h2]
      have : n * (1 + 2 * q) = n + 2 * (n * q) := by ring
      omega
    · omega
  · rw [decide_eq_false h6]
    simp only [Bool.toNat_false, Bool.false_eq_true, if_false]
    constructor
    · rw [← h2]
      have : n * (0 + 2 * q) = 2 * (n * q) := by ring
      omega
    · omega

/-- The two numbers of long division, the quotient and the remainder, for a divisor `0 < n x < 2^v`. -/
theorem divMod (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnv : ∀ x, n x < 2 ^ v)
    (hn0 : ∀ x, 0 < n x) : HasSize S (s + t + w * (14 * (v + 1)))
      fun x => Sum.elim (fun i => (m x / n x).testBit i) fun i => (m x % n x).testBit i := by
  rw [Nat.add_assoc]
  refine hm.share fun S₁ h₁ hm' => (hn.mono_source h₁).share fun S₂ h₂ hn' => ?_
  replace hm' := hm'.mono_source h₂
  have h := HasSize.loop (S := S₂) (s := 0) (c := fun _ => 14 * (v + 1))
    (St := fun i x => Sum.elim (fun j => (m x / 2 ^ (w - i) / n x).testBit j)
      fun j => (m x / 2 ^ (w - i) % n x).testBit j) ?_ w fun i hi S₃ h₃ hSt => ?_
  · refine (h.congr fun x k => ?_).mono (le_of_eq (by simp))
    simp
  · refine (HasSize.const S₂ fun _ => false).congr fun x k => ?_
    beta_reduce
    rw [Nat.sub_zero, Nat.div_eq_of_lt (hmw x), Nat.zero_div, Nat.zero_mod]
    rcases k with k | k <;> simp
  · have hq : NatSize S₃ 0 fun x => m x / 2 ^ (w - i) / n x := hSt.wire Sum.inl
    have hr : NatSize S₃ 0 fun x => m x / 2 ^ (w - i) % n x := hSt.wire Sum.inr
    replace hm' := hm'.mono_source h₃
    replace hn' := hn'.mono_source h₃
    have hd := consBit (hm'.bit (w - (i + 1))) hr
    have hdv (x : X) : ((m x).testBit (w - (i + 1))).toNat + 2 * (m x / 2 ^ (w - i) % n x) < 2 ^ (v + 1) := by
      have h1 := Nat.mod_lt (m x / 2 ^ (w - i)) (hn0 x)
      have h2 := hnv x
      have h3 := Bool.toNat_le ((m x).testBit (w - (i + 1)))
      rw [pow_succ]
      omega
    have hnv' (x : X) : n x < 2 ^ (v + 1) :=
      (hnv x).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self v))
    have hcmp := hn'.le hd hnv' hdv
    have key : HasSize S₃ (6 * (v + 1) + 8 * (v + 1)) fun x =>
        Sum.elim (fun j => (m x / 2 ^ (w - (i + 1)) / n x).testBit j)
          fun j => (m x / 2 ^ (w - (i + 1)) % n x).testBit j := by
      refine BitSize.share (hcmp.mono (by omega)) fun S₄ h₄ hc => ?_
      have hsub := (hd.mono_source h₄).sub (ite_zero (BitSize.of_mem hc) (hn'.mono_source h₄) hnv) hdv
        (w := v + 1) fun x => by
          split_ifs
          exacts [hnv' x, Nat.two_pow_pos _]
      have hquot := consBit (BitSize.of_mem hc) (hq.mono_source h₄)
      refine ((HasSize.prod hquot hsub).congr fun x k => ?_).mono (by omega)
      have h1 : m x / 2 ^ (w - (i + 1)) =
          ((m x).testBit (w - (i + 1))).toNat + 2 * (m x / 2 ^ (w - i)) := by
        have h2 : w - i = (w - (i + 1)) + 1 := by omega
        have h3 := Nat.div_add_mod (m x / 2 ^ (w - (i + 1))) 2
        rw [h2, pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (m x / 2 ^ (w - (i + 1))) with h4 | h4 <;> rw [h4] at h3 ⊢ <;>
          simp <;> omega
      have h2 := divMod_step (m x / 2 ^ (w - i)) (hn0 x) (Bool.toNat_le ((m x).testBit (w - (i + 1))))
      rw [h1, h2.1, h2.2]
    exact key.mono (by beta_reduce; omega)

/-- **Division** with remainder, for `m x < 2^w` and `0 < n x < 2^v`. -/
theorem div (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnv : ∀ x, n x < 2 ^ v)
    (hn0 : ∀ x, 0 < n x) : NatSize S (s + t + w * (14 * (v + 1))) fun x => m x / n x :=
  (divMod hm hn hmw hnv hn0).wire Sum.inl

theorem modNat (hm : NatSize S s m) (hn : NatSize S t n) (hmw : ∀ x, m x < 2 ^ w) (hnv : ∀ x, n x < 2 ^ v)
    (hn0 : ∀ x, 0 < n x) : NatSize S (s + t + w * (14 * (v + 1))) fun x => m x % n x :=
  (divMod hm hn hmw hnv hn0).wire Sum.inr

/-- **Square roots**, rounded down, of a number below `4^w`. -/
theorem sqrt (hm : NatSize S s m) (hmw : ∀ x, m x < 4 ^ w) :
    NatSize S (s + w * (26 * (w + 1) ^ 2)) fun x => Nat.sqrt (m x) := by
  refine hm.shareNat fun S₁ h₁ hm' => ?_
  have h := loop (S := S₁) (s := 0) (a := fun i x => Nat.sqrt (m x / 4 ^ (w - i)))
    (c := fun _ => 26 * (w + 1) ^ 2)
    ((const S₁ 0).congr fun x => by
      beta_reduce
      rw [Nat.sub_zero, Nat.div_eq_of_lt (hmw x), Nat.sqrt_zero]) w ?_
  · exact (h.congr fun x => by simp).mono (le_of_eq (by simp))
  · intro i hi S₂ h₂ ha
    replace hm' := hm'.mono_source h₂
    have hM := hm'.shiftRight (2 * (w - (i + 1)))
    have h1 := consBit (BitSize.const S₂ true) ha
    have hbound (x : X) : true.toNat + 2 * Nat.sqrt (m x / 4 ^ (w - i)) < 2 ^ (w + 1) := by
      have h2 : Nat.sqrt (m x / 4 ^ (w - i)) < 2 ^ w := by
        rw [Nat.sqrt_lt', ← pow_mul, mul_comm w 2, pow_mul]
        exact (Nat.div_le_self _ _).trans_lt (hmw x)
      rw [pow_succ, Bool.toNat_true]
      omega
    have h3 := h1.mul h1 hbound hbound
    have h4 := h3.le hM (w := 2 * (w + 1)) (fun x => ?_) fun x => ?_
    · have h5 := consBit h4 ha
      refine (h5.congr fun x => ?_).mono ?_
      · have e1 : m x / 4 ^ (w - i) = m x / 2 ^ (2 * (w - (i + 1))) / 4 := by
          rw [Nat.div_div_eq_div_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, ← pow_succ]
          congr 2
          omega
        have e2 : m x / 4 ^ (w - (i + 1)) = m x / 2 ^ (2 * (w - (i + 1))) := by
          rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
        beta_reduce
        rw [e1, e2]
        generalize m x / 2 ^ (2 * (w - (i + 1))) = M
        have h6 := Nat.sqrt_le' (M / 4)
        have h7 := Nat.lt_succ_sqrt' (M / 4)
        generalize Nat.sqrt (M / 4) = a at *
        have h8 : 4 * a ^ 2 ≤ M := by omega
        have h9 : M < 4 * (a + 1) ^ 2 := by
          rw [Nat.succ_eq_add_one] at h7
          omega
        rw [Bool.toNat_true]
        by_cases h10 : (1 + 2 * a) * (1 + 2 * a) ≤ M
        · rw [decide_eq_true h10, Bool.toNat_true]
          refine (Nat.eq_sqrt'.mpr ⟨?_, ?_⟩).symm <;> nlinarith
        · rw [decide_eq_false h10, Bool.toNat_false]
          refine (Nat.eq_sqrt'.mpr ⟨?_, ?_⟩).symm <;> nlinarith
      · nlinarith
    · have h5 := Nat.mul_lt_mul'' (hbound x) (hbound x)
      rwa [← pow_add, ← two_mul] at h5
    · refine (Nat.div_le_self _ _).trans_lt ((hmw x).trans_le ?_)
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The bits `n x = f j`, for finitely many given numbers `f j`, and `n x < 2^w`. -/
theorem eqConst [Fintype J] {n : X → ℕ} (hn : NatSize S s n) (hw : ∀ x, n x < 2 ^ w) (f : J → ℕ) :
    HasSize S (s + Fintype.card J * w) fun x j => decide (n x = f j) := by
  refine hn.share fun S' _ hn' => ?_
  have h := HasSize.of_bits (S := S') (F := fun x j => decide (n x = f j)) (s := fun _ => w) fun j => by
    by_cases hj : f j < 2 ^ w
    · have h1 := BitSize.forall_mem (range w) (fun i b => b == (f j).testBit i) hn'
      refine (h1.congr fun x => ?_).mono (by simp)
      refine decide_eq_decide.mpr ⟨fun h i _ => by simp [h], fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
      by_cases hi : i < w
      · exact beq_iff_eq.mp (h i (mem_range.mpr hi))
      · rw [testBit_eq_false_of_lt (hw x) (not_lt.mp hi), testBit_eq_false_of_lt hj (not_lt.mp hi)]
    · refine ((BitSize.const S' false).congr fun x => ?_).mono (Nat.zero_le _)
      exact decide_eq_false fun h => hj (h ▸ hw x)
  simpa using h

end NatSize

end LocalExpectations
