import LocalExpectations.LocalWords
import LocalExpectations.DigitAlgebra
import LocalExpectations.ConvertInput
import LocalExpectations.TableCircuits

/-!
# The input of the local computations: digits of the Hamiltonian and of the label

The programs of Proposition 2 read the Hamiltonian digit by digit. This file describes the memory as a
configuration of bits with positions on the torus (`Bits` in LocalWords.lean), and the Hamiltonian as a
function of these bits.

* `HamEntry` lists the real numbers that describe a Hamiltonian: the real and imaginary parts of the entries
  of the local terms. `digitValue p q g` is the number with the digits `g`, if only the digits of weight at
  least `2^{-q}` are used.
* `digitHam b p p₀ q h` is the Hamiltonian with the digits `h`. It is defined for all digits. A term is the
  Hermitian part of the given matrix. If this matrix is larger than any term of a Hamiltonian with the bound
  `b`, then the term is replaced by zero. The test for this uses only the digits of weight at least
  `2^{-p₀}`. The term on `Z` depends only on its own digits, so the norms at a site have the bound
  `inputBound R b`, which is larger than `b`.
* `InputShape` collects the numbers of a local computation. For `𝒮 : InputShape L R b p`: `𝒮.bits` are the
  input bits, `𝒮.digits x` and `𝒮.label x` are the digits of the Hamiltonian and the label in the input `x`.
* `𝒮.ham` is the Hamiltonian as a function of the input (`InputHam`), and `𝒮.rounded x` is the rounded
  Hamiltonian, which uses only the digits of weight at least `2^{-p₀}`. The terms differ by at most
  `2^{ballCard R + 1 - p₀}` (`norm_rounded_sub_le`). A term of the rounded Hamiltonian has a bounded number
  of values (`ncard_rounded_term_le`) and does not depend on the low digits (`rounded_term_congr_fst`).
* `𝒮.valid` are the inputs that occur: the exact digits of a Hamiltonian with the bound `b`, and any label.
  For these inputs `𝒮.ham` gives back the Hamiltonian, `IsInput.term_eq`.
* `card_bitsAt_le`, `card_digitsAt_le`, `two_pow_le_weight`: the numbers for `LocalSizes` in
  TableCircuits.lean.
* `𝒮.read lay label m` are the input bits in the memory `m`, and `isInput_read` says that they are the
  digits of the data in the memory.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-! ### Linear functions of digits -/

/-- The digit norm of a linear function. -/
theorem digitNorm_linear_le {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] {R : J → ℝ}
    (hR : ∀ j, 1 ≤ R j) (c : J → E) :
    digitNorm R (fun y => ∑ j, if y j = true then c j else 0) ≤ ∑ j, R j * ‖c j‖ := by
  have h1 (T : Finset J) : digitCoeff (fun y : J → Bool => ∑ j, if y j = true then c j else 0) T =
      ∑ j, if T = {j} then c j else 0 := by
    rw [digitCoeff_eq_mob]
    refine mob_unique (c := fun T => ∑ j, if T = {j} then c j else 0) (fun S => ?_) T
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq' S.powerset {j} fun _ => c j]
    simp
  rw [digitNorm]
  have h2 (T : Finset J) : (∏ j ∈ T, R j) * ‖digitCoeff
      (fun y : J → Bool => ∑ j, if y j = true then c j else 0) T‖ ≤
      ∑ j, if T = {j} then R j * ‖c j‖ else 0 := by
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (prod_nonneg fun j _ => zero_le_one.trans (hR j))).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h
    · rw [h, prod_singleton]
    · rw [norm_zero, mul_zero]
  refine (sum_le_sum fun T _ => h2 T).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  exact ((sum_eq_single ({j} : Finset J) (fun T _ hT => if_neg hT) fun h => absurd (mem_univ _) h).trans
      (if_pos rfl)).le

variable {L R : ℕ}

/-! ### The digits of the Hamiltonian -/

/-- The names of the real numbers that describe the Hamiltonian: the entries of the local terms, and for
each of them the real part (`false`) and the imaginary part (`true`). -/
abbrev HamEntry (L R : ℕ) := (Σ Z : Patch L R, (Z.1 → Fin 2) × (Z.1 → Fin 2)) × Bool

/-- The position of an entry: a site of the set `Z` of the local term. -/
def HamEntry.site (e : HamEntry L R) : Site L := e.1.1.2.1.choose

theorem HamEntry.site_mem (e : HamEntry L R) : e.site ∈ e.1.1.1 := e.1.1.2.1.choose_spec

/-- All digits of the Hamiltonian: `w` binary digits for every number, the lowest digit first. -/
abbrev HamDigits (L R w : ℕ) := HamEntry L R → Fin w → Bool

/-- The number with the digits `g`, in the format of `Mem.fixed` with `p` digits after the point. Only the
digits of weight at least `2^{-q}` are used. The weight of the digit `i` is `2^{i - p}`. -/
def digitValue (p q : ℕ) {w : ℕ} (g : Fin w → Bool) : ℝ :=
  ((∑ i : Fin w, if p ≤ i + q ∧ g i = true then (2 : ℝ) ^ (i : ℕ) else 0) - 2 ^ (w - 1)) / 2 ^ p

section Values
variable {w p : ℕ}

theorem sum_two_pow_le (n : ℕ) : ∑ i ∈ range n, (2 : ℝ) ^ i ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

/-- The effect of the digits of small weight. -/
theorem abs_digitValue_sub_le {q q' : ℕ} (hq : q ≤ q') (g : Fin w → Bool) :
    |digitValue p q' g - digitValue p q g| ≤ 1 / 2 ^ q := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have h2 (i : ℕ) : (0 : ℝ) < 2 ^ i := by positivity
  have h1 : digitValue p q' g - digitValue p q g =
      (∑ i : Fin w, if (i : ℕ) + q < p ∧ p ≤ i + q' ∧ g i = true then (2 : ℝ) ^ (i : ℕ) else 0) / 2 ^ p := by
    rw [digitValue, digitValue, ← sub_div, sub_sub_sub_cancel_right, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h3 : g i = true
    · by_cases h4 : p ≤ i + q
      · rw [if_pos ⟨by omega, h3⟩, if_pos ⟨h4, h3⟩, if_neg fun h => by omega, sub_self]
      · by_cases h5 : p ≤ i + q'
        · rw [if_pos ⟨h5, h3⟩, if_neg fun h => h4 h.1, if_pos ⟨by omega, h5, h3⟩, sub_zero]
        · rw [if_neg fun h => h5 h.1, if_neg fun h => h4 h.1, if_neg fun h => h5 h.2.1, sub_zero]
    · rw [if_neg fun h => h3 h.2, if_neg fun h => h3 h.2, if_neg fun h => h3 h.2.2, sub_zero]
  have h3 : (∑ i : Fin w, if (i : ℕ) + q < p ∧ p ≤ i + q' ∧ g i = true then (2 : ℝ) ^ (i : ℕ) else 0) ≤
      ∑ i ∈ range (p - q), (2 : ℝ) ^ i := by
    calc _ ≤ ∑ i : Fin w, if (i : ℕ) + q < p then (2 : ℝ) ^ (i : ℕ) else 0 := sum_le_sum fun i _ => by
          split_ifs with h4 h5
          · exact le_rfl
          · exact absurd h4.1 h5
          · exact (h2 _).le
          · exact le_rfl
      _ = ∑ i ∈ range w, if i + q < p then (2 : ℝ) ^ i else 0 :=
          Fin.sum_univ_eq_sum_range (fun i => if i + q < p then (2 : ℝ) ^ i else 0) w
      _ = ∑ i ∈ (range w).filter fun i => i + q < p, (2 : ℝ) ^ i := (sum_filter _ _).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => by
          rw [mem_filter] at hi
          rw [mem_range]
          omega) fun i _ _ => (h2 i).le
  rw [h1, abs_of_nonneg (div_nonneg (sum_nonneg fun i _ => by split_ifs; exacts [(h2 _).le, le_rfl]) h2p.le),
    div_le_div_iff₀ h2p (h2 q), one_mul]
  rcases le_or_gt q p with h4 | h4
  · calc _ ≤ 2 ^ (p - q) * 2 ^ q := mul_le_mul_of_nonneg_right (h3.trans (sum_two_pow_le _)) (h2 q).le
      _ = 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel h4]
  · rw [Nat.sub_eq_zero_of_le h4.le, range_zero, sum_empty] at h3
    exact (mul_nonpos_of_nonpos_of_nonneg h3 (h2 q).le).trans h2p.le

theorem digitValue_congr {q : ℕ} {g g' : Fin w → Bool} (h : ∀ i : Fin w, p ≤ i + q → g i = g' i) :
    digitValue p q g = digitValue p q g' := by
  rw [digitValue, digitValue]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p ≤ i + q
  · rw [h i hi]
  · rw [if_neg fun h => hi h.1, if_neg fun h => hi h.1]

/-- There are no digits of weight below `2^{-p}`. -/
theorem digitValue_of_le {q : ℕ} (hq : p ≤ q) (g : Fin w → Bool) : digitValue p q g = digitValue p p g := by
  rw [digitValue, digitValue]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [if_congr (and_congr (iff_of_true (by omega) (Nat.le_add_left _ _)) Iff.rfl) rfl rfl]

theorem Mem.nat_ofFn_eq_sum (m : Mem) (a : Fin w → ℕ) :
    m.nat (List.ofFn a) = ∑ i, if m (a i) = true then 2 ^ (i : ℕ) else 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.ofFn_succ, Mem.nat, ih, Fin.sum_univ_succ, mul_sum]
    congr 1
    · cases m (a 0) <;> simp
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]
      split_ifs <;> ring

/-- A number in the memory in terms of its digits. -/
theorem Mem.fixed_ofFn (m : Mem) (a : Fin w → ℕ) :
    m.fixed p (List.ofFn a) = digitValue p p fun i => m (a i) := by
  rw [Mem.fixed, Mem.nat_ofFn_eq_sum, List.length_ofFn, digitValue]
  congr 2
  push_cast
  exact sum_congr rfl fun i _ => by simp

end Values

section Torus
variable [NeZero L]

/-- The local term on the set `Z` with the numbers `ρ`: the Hermitian part of the matrix. -/
def hamTerm (ρ : HamEntry L R → ℝ) (Z : Finset (Site L)) : Op (Site L) 2 :=
  symTerm 0 (fun e : Entry L R 0 => Sum.elim (fun q => ρ (q, e.2)) (fun _ => 0) e.1) Z

variable {ρ ρ' : HamEntry L R → ℝ} {Z : Finset (Site L)}

theorem hamTerm_isHermitian (ρ : HamEntry L R → ℝ) (Z : Finset (Site L)) : (hamTerm ρ Z).IsHermitian :=
  symTerm_isHermitian _ _

theorem hamTerm_supportedOn (ρ : HamEntry L R → ℝ) (Z : Finset (Site L)) : SupportedOn Z (hamTerm ρ Z) :=
  symTerm_supportedOn _ _

theorem hamTerm_range (h : hamTerm ρ Z ≠ 0) : DiamLE Z R := symTerm_range h

theorem hamTerm_of_not (ρ : HamEntry L R → ℝ) (h : ¬(Z.Nonempty ∧ DiamLE Z R)) : hamTerm ρ Z = 0 := dif_neg h

/-- The formula for the matrix on the words of `Z`. -/
theorem hamTerm_eq (ρ : HamEntry L R → ℝ) (hZ : Z.Nonempty ∧ DiamLE Z R) :
    hamTerm ρ Z = embed Z (Matrix.of fun u v =>
      ⟨(ρ (⟨⟨Z, hZ⟩, u, v⟩, false) + ρ (⟨⟨Z, hZ⟩, v, u⟩, false)) / 2,
        (ρ (⟨⟨Z, hZ⟩, u, v⟩, true) - ρ (⟨⟨Z, hZ⟩, v, u⟩, true)) / 2⟩) := by
  rw [hamTerm, symTerm, dif_pos hZ]
  congr 1
  ext u v
  rw [Matrix.of_apply, Matrix.of_apply]
  apply Complex.ext
  · simp [symValue, Entry.swap]
  · simp [symValue, Entry.swap, sub_eq_add_neg]

/-- A term depends only on its own entries. -/
theorem hamTerm_congr (h : ∀ e : HamEntry L R, e.1.1.1 = Z → ρ e = ρ' e) : hamTerm ρ Z = hamTerm ρ' Z := by
  by_cases hZ : Z.Nonempty ∧ DiamLE Z R
  · rw [hamTerm_eq ρ hZ, hamTerm_eq ρ' hZ]
    congr 1
    ext u v
    rw [Matrix.of_apply, Matrix.of_apply, h _ rfl, h _ rfl, h _ rfl, h _ rfl]
  · rw [hamTerm_of_not ρ hZ, hamTerm_of_not ρ' hZ]

theorem hamTerm_add (ρ ρ' : HamEntry L R → ℝ) (Z : Finset (Site L)) :
    hamTerm (fun e => ρ e + ρ' e) Z = hamTerm ρ Z + hamTerm ρ' Z := by
  by_cases hZ : Z.Nonempty ∧ DiamLE Z R
  · rw [hamTerm_eq _ hZ, hamTerm_eq ρ hZ, hamTerm_eq ρ' hZ, ← map_add]
    congr 1
    ext u v
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    apply Complex.ext <;> simp <;> ring
  · rw [hamTerm_of_not _ hZ, hamTerm_of_not ρ hZ, hamTerm_of_not ρ' hZ, add_zero]

theorem hamTerm_smul (c : ℝ) (ρ : HamEntry L R → ℝ) (Z : Finset (Site L)) :
    hamTerm (fun e => c * ρ e) Z = (c : ℂ) • hamTerm ρ Z := by
  by_cases hZ : Z.Nonempty ∧ DiamLE Z R
  · rw [hamTerm_eq _ hZ, hamTerm_eq ρ hZ, ← map_smul]
    congr 1
    ext u v
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply]
    apply Complex.ext <;> simp <;> ring
  · rw [hamTerm_of_not _ hZ, hamTerm_of_not ρ hZ, smul_zero]

theorem hamTerm_zero (Z : Finset (Site L)) : hamTerm (fun _ : HamEntry L R => 0) Z = 0 := by
  have h := hamTerm_smul 0 (fun _ : HamEntry L R => 0) Z
  simpa using h

theorem hamTerm_sub (ρ ρ' : HamEntry L R → ℝ) (Z : Finset (Site L)) :
    hamTerm (fun e => ρ e - ρ' e) Z = hamTerm ρ Z - hamTerm ρ' Z := by
  have h1 := hamTerm_smul (-1) ρ' Z
  have h2 := hamTerm_add ρ (fun e => -1 * ρ' e) Z
  rw [h1] at h2
  have e : (fun e => ρ e - ρ' e) = fun e => ρ e + -1 * ρ' e := funext fun e => by ring
  rw [e, h2]
  push_cast
  rw [neg_one_smul, sub_eq_add_neg]

theorem hamTerm_sum {ι : Type*} (s : Finset ι) (ρ : ι → HamEntry L R → ℝ) (Z : Finset (Site L)) :
    hamTerm (fun e => ∑ j ∈ s, ρ j e) Z = ∑ j ∈ s, hamTerm (ρ j) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hamTerm_zero Z
  | insert a s ha ih =>
    rw [sum_insert ha, ← ih, ← hamTerm_add]
    exact congrArg (fun ρ => hamTerm ρ Z) (funext fun e => sum_insert ha)

/-- The norm of a local term with small numbers. -/
theorem norm_hamTerm_le {s : ℝ} (hs : 0 ≤ s) (h : ∀ e : HamEntry L R, |ρ e| ≤ s) (Z : Finset (Site L)) :
    ‖hamTerm ρ Z‖ ≤ 2 ^ (ballCard R + 1) * s := by
  by_cases hZ : Z.Nonempty ∧ DiamLE Z R
  · rw [hamTerm_eq ρ hZ]
    refine (norm_embed_le _).trans ((Rounding.norm_le_card_mul _ (M := 2 * s) (by linarith) fun u v =>
        ?_).trans ?_)
    · rw [Matrix.of_apply]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 := abs_le.mp (h (⟨⟨Z, hZ⟩, u, v⟩, false))
      have h2 := abs_le.mp (h (⟨⟨Z, hZ⟩, v, u⟩, false))
      have h3 := abs_le.mp (h (⟨⟨Z, hZ⟩, u, v⟩, true))
      have h4 := abs_le.mp (h (⟨⟨Z, hZ⟩, v, u⟩, true))
      have h5 : |(ρ (⟨⟨Z, hZ⟩, u, v⟩, false) + ρ (⟨⟨Z, hZ⟩, v, u⟩, false)) / 2| ≤ s := by
        rw [abs_le]; constructor <;> linarith
      have h6 : |(ρ (⟨⟨Z, hZ⟩, u, v⟩, true) - ρ (⟨⟨Z, hZ⟩, v, u⟩, true)) / 2| ≤ s := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_succ,
        mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact pow_le_pow_right₀ one_le_two (Rounding.card_le_of_diamLE hZ.2)
  · rw [hamTerm_of_not ρ hZ, norm_zero]
    positivity

/-- The exact numbers give the exact local term. -/
theorem hamTerm_eq_term {b : ℝ} {H : Interaction L 2 R b} (h0 : H.term ∅ = 0)
    (h : ∀ e : HamEntry L R, ρ e = Entry.value (k := 0) H 0 (.inl e.1, e.2)) (Z : Finset (Site L)) :
    hamTerm ρ Z = H.term Z := by
  have h1 (p : ℕ) : IsRounding p (H.term Z) (hamTerm ρ Z) :=
    (isRounding_sym (k := 0) (A := 0) (p := p) h0 isHermitian_zero fun e => by
      rcases e with ⟨q | ⟨u, v⟩, im⟩
      · rw [Sum.elim_inl, h, sub_self, abs_zero]
        positivity
      · have : Entry.value H (0 : Op (Fin 0) 2) ((.inr (u, v), im) : Entry L R 0) = 0 := by
          cases im <;> simp [Entry.value, part]
        rw [this, Sum.elim_inr, sub_self, abs_zero]
        positivity).1 Z
  have h2 {t : ℝ} (ht : ∀ p : ℕ, |t| ≤ 1 / 2 ^ p) : t = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hne) (show (1 / 2 : ℝ) < 1 by norm_num)
    have := ht p
    rw [div_pow, one_pow] at hp
    linarith
  ext i j
  apply Complex.ext
  · exact sub_eq_zero.mp (h2 fun p => (h1 p i j).1)
  · exact sub_eq_zero.mp (h2 fun p => (h1 p i j).2)

end Torus

/-! ### Hamiltonians that are given by digits -/

section Torus
variable [NeZero L] {b : ℝ} {p p₀ q w : ℕ} {h h' : HamDigits L R w} {Z : Finset (Site L)}

/-- **The local terms of a Hamiltonian that is given by digits.** Only the digits of weight at least
`2^{-q}` are used. If the term with the digits of weight at least `2^{-p₀}` has a norm above `|b| + 1 / 2`,
then the term is replaced by zero. This never happens for the digits of a Hamiltonian with the bound `b`. -/
def digitTerm (b : ℝ) (p p₀ q : ℕ) (h : HamDigits L R w) (Z : Finset (Site L)) : Op (Site L) 2 :=
  if ‖hamTerm (fun e => digitValue p p₀ (h e)) Z‖ ≤ |b| + 1 / 2 then
    hamTerm (fun e => digitValue p q (h e)) Z
  else 0

theorem digitTerm_isHermitian (h : HamDigits L R w) (Z : Finset (Site L)) :
    (digitTerm b p p₀ q h Z).IsHermitian := by
  rw [digitTerm]
  split_ifs
  exacts [hamTerm_isHermitian _ _, isHermitian_zero]

theorem digitTerm_supportedOn (h : HamDigits L R w) (Z : Finset (Site L)) :
    SupportedOn Z (digitTerm b p p₀ q h Z) := by
  rw [digitTerm]
  split_ifs
  exacts [hamTerm_supportedOn _ _, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩]

theorem digitTerm_range (h0 : digitTerm b p p₀ q h Z ≠ 0) : DiamLE Z R := by
  rw [digitTerm] at h0
  split_ifs at h0
  exacts [hamTerm_range h0, absurd rfl h0]

theorem digitTerm_empty (h : HamDigits L R w) : digitTerm b p p₀ q h ∅ = 0 := by
  have h0 : ¬((∅ : Finset (Site L)).Nonempty ∧ DiamLE (∅ : Finset (Site L)) R) := fun h =>
    not_nonempty_empty h.1
  rw [digitTerm, hamTerm_of_not _ h0, hamTerm_of_not _ h0, ite_self]

/-- The effect of the digits of small weight on a term. -/
theorem norm_hamTerm_sub_le {q q' : ℕ} (hq : q ≤ q') (h : HamDigits L R w) (Z : Finset (Site L)) :
    ‖hamTerm (fun e => digitValue p q' (h e)) Z - hamTerm (fun e => digitValue p q (h e)) Z‖ ≤
      2 ^ (ballCard R + 1) / 2 ^ q := by
  rw [← hamTerm_sub, div_eq_mul_one_div]
  exact norm_hamTerm_le (by positivity) (fun e => abs_digitValue_sub_le hq (h e)) Z

theorem norm_digitTerm_le (h : HamDigits L R w) (Z : Finset (Site L)) :
    ‖digitTerm b p p₀ q h Z‖ ≤ |b| + 1 / 2 + 2 ^ (ballCard R + 1) := by
  have h0 : (0 : ℝ) ≤ 2 ^ (ballCard R + 1) := by positivity
  rw [digitTerm]
  split_ifs with h1
  · have h2 : ‖hamTerm (fun e => digitValue p q (h e)) Z - hamTerm (fun e => digitValue p p₀ (h e)) Z‖ ≤
        2 ^ (ballCard R + 1) := by
      have h3 (n : ℕ) : (2 : ℝ) ^ (ballCard R + 1) / 2 ^ n ≤ 2 ^ (ballCard R + 1) :=
        div_le_self h0 (one_le_pow₀ one_le_two)
      rcases le_total p₀ q with h4 | h4
      · exact (norm_hamTerm_sub_le h4 h Z).trans (h3 _)
      · rw [norm_sub_rev]
        exact (norm_hamTerm_sub_le h4 h Z).trans (h3 _)
    calc _ = ‖hamTerm (fun e => digitValue p p₀ (h e)) Z +
          (hamTerm (fun e => digitValue p q (h e)) Z - hamTerm (fun e => digitValue p p₀ (h e)) Z)‖ := by
          rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  · rw [norm_zero]
    positivity

/-- The bound for the norms at a site, for any digits. The terms can be chosen independently, so the bound
is larger than `b`. The first factor bounds the number of sets of diameter at most `R` that contain a site.
-/
def inputBound (R : ℕ) (b : ℝ) : ℝ := 2 ^ ballCard R * (|b| + 1 / 2 + 2 ^ (ballCard R + 1))

theorem le_inputBound (R : ℕ) (b : ℝ) : b ≤ inputBound R b := by
  have h1 : (1 : ℝ) ≤ 2 ^ ballCard R := one_le_pow₀ one_le_two
  have h2 : (0 : ℝ) ≤ 2 ^ (ballCard R + 1) := by positivity
  rw [inputBound]
  calc b ≤ |b| := le_abs_self b
    _ ≤ |b| + 1 / 2 + 2 ^ (ballCard R + 1) := by linarith
    _ ≤ _ := le_mul_of_one_le_left (by positivity) h1

/-- **The Hamiltonian that is given by digits**, for any digits. -/
def digitHam (b : ℝ) (p p₀ q : ℕ) (h : HamDigits L R w) : Interaction L 2 R (inputBound R b) where
  term := digitTerm b p p₀ q h
  hermitian := digitTerm_isHermitian h
  support := digitTerm_supportedOn h
  range _ := digitTerm_range
  strength i := by
    classical
    calc ∑ Z with i ∈ Z, ‖digitTerm b p p₀ q h Z‖
        ≤ ∑ Z : Finset (Site L) with i ∈ Z, if DiamLE Z R then |b| + 1 / 2 + 2 ^ (ballCard R + 1) else 0 :=
          sum_le_sum fun Z _ => by
            split_ifs with hZ
            · exact norm_digitTerm_le h Z
            · rw [by_contra fun h0 => hZ (digitTerm_range h0), norm_zero]
      _ = #{Z : Finset (Site L) | i ∈ Z ∧ DiamLE Z R} * (|b| + 1 / 2 + 2 ^ (ballCard R + 1)) := by
          rw [← Finset.sum_filter, Finset.filter_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [inputBound]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Rounding.card_sets_le R i

/-- A term depends only on its own digits. -/
theorem digitTerm_congr
    (hh : ∀ e : HamEntry L R, e.1.1.1 = Z → ∀ i : Fin w, p ≤ i + p₀ ∨ p ≤ i + q → h e i = h' e i) :
    digitTerm b p p₀ q h Z = digitTerm b p p₀ q h' Z := by
  have h1 : hamTerm (fun e => digitValue p p₀ (h e)) Z = hamTerm (fun e => digitValue p p₀ (h' e)) Z :=
    hamTerm_congr fun e he => digitValue_congr fun i hi => hh e he i (Or.inl hi)
  have h2 : hamTerm (fun e => digitValue p q (h e)) Z = hamTerm (fun e => digitValue p q (h' e)) Z :=
    hamTerm_congr fun e he => digitValue_congr fun i hi => hh e he i (Or.inr hi)
  rw [digitTerm, digitTerm, h1, h2]

/-- Two Hamiltonians with the same high digits are close to each other. -/
theorem norm_digitTerm_sub_le {q' : ℕ} (hq : q ≤ q') (h : HamDigits L R w) (Z : Finset (Site L)) :
    ‖digitTerm b p p₀ q' h Z - digitTerm b p p₀ q h Z‖ ≤ 2 ^ (ballCard R + 1) / 2 ^ q := by
  rw [digitTerm, digitTerm]
  split_ifs
  · exact norm_hamTerm_sub_le hq h Z
  · rw [sub_zero, norm_zero]
    positivity

/-- **Exact digits.** For the digits of a Hamiltonian with the bound `b` nothing is replaced. -/
theorem digitTerm_eq_term (hp₀ : ballCard R + 2 ≤ p₀) {H : Interaction L 2 R b} (h0 : H.term ∅ = 0)
    (hh : ∀ e : HamEntry L R, digitValue p p (h e) = Entry.value (k := 0) H 0 (.inl e.1, e.2))
    (Z : Finset (Site L)) : digitTerm b p p₀ p h Z = H.term Z := by
  have h1 : hamTerm (fun e => digitValue p p (h e)) Z = H.term Z := hamTerm_eq_term h0 hh Z
  rw [digitTerm, if_pos, h1]
  have h3 : ‖H.term Z‖ ≤ |b| := by
    rcases Z.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · rw [h0, norm_zero]
      exact abs_nonneg b
    · exact ((single_le_sum (f := fun Z => ‖H.term Z‖) (fun Z _ => norm_nonneg _)
        (mem_filter.mpr ⟨mem_univ Z, hy⟩)).trans (H.strength y)).trans (le_abs_self b)
  have h4 : (2 : ℝ) ^ (ballCard R + 1) / 2 ^ p₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ one_le_two hp₀
  rcases le_total p p₀ with hp | hp
  · simp only [digitValue_of_le hp]
    rw [h1]
    linarith
  have h2 := norm_hamTerm_sub_le (p := p) hp h Z
  rw [h1] at h2
  calc _ = ‖H.term Z - (H.term Z - hamTerm (fun e => digitValue p p₀ (h e)) Z)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end Torus

/-! ### The input bits -/

/-- **The shape of the input** of the local computations, for Hamiltonians of range `R` with the bound `b`
that are given with `p` digits after the point. * A label has `d` digits, and the digit `f` belongs to the
site `posLabel f`. * The rounded Hamiltonian uses the digits of weight at least `2^{-p₀}`, where `p₀` is
larger than a constant that depends on `R`. * The digits of weight at least `2^{-p₁}` are read from tables,
together with the label. The others are the low digits. The digit of weight `2^{-j}` has the weight `2^{j -
p₂}` in `digitNorm`. -/
structure InputShape (L R : ℕ) (b : ℝ) (p : ℕ) where
  d : ℕ
  posLabel : Fin d → Site L
  p₀ : ℕ
  p₁ : ℕ
  p₂ : ℕ
  le_p₀ : ballCard R + 2 ≤ p₀
  p₀_le : p₀ ≤ p₁
  p₂_le : p₂ ≤ p₁

namespace InputShape
variable {b : ℝ} {p k : ℕ} [NeZero L] (𝒮 : InputShape L R b p)

/-- **The input bits.** The bits `I` are the digits of the label and the high digits of the Hamiltonian, the
bits `J` are the low digits of the Hamiltonian. -/
def bits : Bits L where
  I := Fin 𝒮.d ⊕ {q : HamEntry L R × Fin (width b p) // p ≤ q.2 + 𝒮.p₁}
  J := {q : HamEntry L R × Fin (width b p) // ¬p ≤ q.2 + 𝒮.p₁}
  fintypeI := Fintype.ofFinite _
  decI := Classical.decEq _
  fintypeJ := Fintype.ofFinite _
  decJ := Classical.decEq _
  posI := Sum.elim 𝒮.posLabel fun q => q.1.1.site
  posJ q := q.1.1.site
  R q := 2 ^ (p - q.1.2 - 𝒮.p₂)
  one_le_R _ := one_le_pow₀ one_le_two

/-- The digits of the Hamiltonian in the input. -/
def digits (x : 𝒮.bits.Cfg) : HamDigits L R (width b p) := fun e i =>
  if h : p ≤ i + 𝒮.p₁ then x.1 (.inr ⟨(e, i), h⟩) else x.2 ⟨(e, i), h⟩

/-- The label in the input. -/
def label (x : 𝒮.bits.Cfg) : Fin 𝒮.d → Fin 2 := fun f => if x.1 (.inl f) then 1 else 0

variable {𝒮}

theorem digits_of_le {x : 𝒮.bits.Cfg} {e : HamEntry L R} {i : Fin (width b p)} (h : p ≤ i + 𝒮.p₁) :
    𝒮.digits x e i = x.1 (.inr ⟨(e, i), h⟩) := dif_pos h

theorem digits_of_not_le {x : 𝒮.bits.Cfg} {e : HamEntry L R} {i : Fin (width b p)} (h : ¬p ≤ i + 𝒮.p₁) :
    𝒮.digits x e i = x.2 ⟨(e, i), h⟩ := dif_neg h

/-- The digits of an entry are bits at its position. -/
theorem digits_congr {S : Finset (Site L)} {x x' : 𝒮.bits.Cfg} (hx : 𝒮.bits.AgreeOn S x x') {e : HamEntry L R}
    (he : e.site ∈ S) : 𝒮.digits x e = 𝒮.digits x' e := funext fun i => by
  by_cases h : p ≤ i + 𝒮.p₁
  · rw [digits_of_le h, digits_of_le h]
    exact hx.1 (.inr ⟨(e, i), h⟩) he
  · rw [digits_of_not_le h, digits_of_not_le h]
    exact hx.2 ⟨(e, i), h⟩ he

theorem label_congr {S : Finset (Site L)} {x x' : 𝒮.bits.Cfg} (hx : 𝒮.bits.AgreeOn S x x') {f : Fin 𝒮.d}
    (hf : 𝒮.posLabel f ∈ S) : 𝒮.label x f = 𝒮.label x' f := by
  rw [label, label, hx.1 (.inl f) hf]

variable (𝒮)

/-- The bound for the influence of the low digits on a local term. -/
def lowBound (R p p₂ : ℕ) : ℝ := 2 ^ (3 * ballCard R + 2) * p / 2 ^ p₂

open scoped Classical in
/-- The number of entries of one local term. -/
theorem card_entries_le (Z : Finset (Site L)) :
    #{e : HamEntry L R | e.1.1.1 = Z} ≤ 2 ^ (2 * ballCard R + 1) := by
  by_cases hZ : Z.Nonempty ∧ DiamLE Z R
  · calc #{e : HamEntry L R | e.1.1.1 = Z} ≤ #(univ : Finset (((Z → Fin 2) × (Z → Fin 2)) × Bool)) := by
          refine card_le_card_of_surjOn (fun q => ((⟨⟨Z, hZ⟩, q.1⟩, q.2) : HamEntry L R)) fun e he => ?_
          obtain ⟨⟨⟨Z', hZ'⟩, u⟩, im⟩ := e
          have h1 : Z' = Z := (mem_filter.mp (mem_coe.mp he)).2
          subst h1
          exact ⟨(u, im), mem_coe.mpr (mem_univ _), rfl⟩
      _ = 2 ^ (2 * #Z + 1) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin,
            Fintype.card_bool, pow_succ, two_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by have := Rounding.card_le_of_diamLE hZ.2; omega)
  · rw [filter_eq_empty_iff.mpr fun e _ he => hZ (by rw [← he]; exact e.1.1.2), card_empty]
    exact Nat.zero_le _

/-- The low digits change a term little. -/
theorem digitNorm_low_le (Z : Finset (Site L)) (u : 𝒮.bits.I → Bool) :
    digitNorm 𝒮.bits.R (fun y => digitTerm b p 𝒮.p₀ p (𝒮.digits (u, y)) Z -
      digitTerm b p 𝒮.p₀ p (𝒮.digits (u, fun _ => false)) Z) ≤ lowBound R p 𝒮.p₂ := by
  classical
  have h0 : 0 ≤ lowBound R p 𝒮.p₂ := by rw [lowBound]; positivity
  -- the test depends on the table bits only
  have h1 (y : 𝒮.bits.J → Bool) : hamTerm (fun e => digitValue p 𝒮.p₀ (𝒮.digits (u, y) e)) Z =
      hamTerm (fun e => digitValue p 𝒮.p₀ (𝒮.digits (u, fun _ => false) e)) Z :=
    hamTerm_congr fun e _ => digitValue_congr fun i hi => by
      have h2 : p ≤ i + 𝒮.p₁ := hi.trans (Nat.add_le_add_left 𝒮.p₀_le _)
      rw [digits_of_le h2, digits_of_le h2]
  simp only [digitTerm, h1]
  split_ifs with h2
  swap
  · simp only [sub_self]
    rw [digitNorm_const, norm_zero]
    exact h0
  -- the difference is a linear function of the low digits
  let c : 𝒮.bits.J → Op (Site L) 2 := fun j =>
    hamTerm (fun e => if e = j.1.1 then (2 : ℝ) ^ (j.1.2 : ℕ) / 2 ^ p else 0) Z
  have h3 (y : 𝒮.bits.J → Bool) : hamTerm (fun e => digitValue p p (𝒮.digits (u, y) e)) Z -
      hamTerm (fun e => digitValue p p (𝒮.digits (u, fun _ => false) e)) Z = ∑ j,
          if y j = true then c j else 0 := by
    have h4 : ∀ j, (if y j = true then c j else 0) =
        hamTerm (fun e => if y j = true then if e = j.1.1 then (2 : ℝ) ^ (j.1.2 : ℕ) / 2 ^ p else 0 else 0)
        Z := fun j => by
      split_ifs
      · rfl
      · exact (hamTerm_zero Z).symm
    rw [sum_congr rfl fun j _ => h4 j, ← hamTerm_sum, ← hamTerm_sub]
    refine congrArg (fun ρ => hamTerm ρ Z) (funext fun e => ?_)
    rw [digitValue, digitValue, ← sub_div, sub_sub_sub_cancel_right, ← sum_sub_distrib, sum_div]
    -- compare digit by digit
    have h5 : ∀ i : Fin (width b p),
        ((if p ≤ i + p ∧ 𝒮.digits (u, y) e i = true then (2 : ℝ) ^ (i : ℕ) else 0) -
        if p ≤ i + p ∧ 𝒮.digits (u, fun _ => false) e i = true then (2 : ℝ) ^ (i : ℕ) else 0) / 2 ^ p =
          if hi : ¬p ≤ i + 𝒮.p₁ then (if y ⟨(e, i), hi⟩ = true then (2 : ℝ) ^ (i : ℕ) / 2 ^ p else 0)
          else 0 := fun i => by
      have hp : p ≤ (i : ℕ) + p := Nat.le_add_left _ _
      by_cases hi : p ≤ i + 𝒮.p₁
      · rw [digits_of_le hi, digits_of_le hi, sub_self, zero_div, dif_neg (not_not.mpr hi)]
      · rw [digits_of_not_le hi, digits_of_not_le hi, dif_pos hi]
        by_cases hy : y ⟨(e, i), hi⟩ = true
        · rw [if_pos ⟨hp, hy⟩, if_neg fun h => Bool.false_ne_true h.2, if_pos hy, sub_zero]
        · rw [if_neg fun h => hy h.2, if_neg fun h => Bool.false_ne_true h.2, if_neg hy, sub_zero, zero_div]
    rw [sum_congr rfl fun i _ => h5 i]
    -- both sides are sums over the low digits of the entry `e`
    symm
    calc ∑ j : 𝒮.bits.J, (if y j = true then if e = j.1.1 then (2 : ℝ) ^ (j.1.2 : ℕ) / 2 ^ p else 0 else 0)
        = ∑ q : HamEntry L R × Fin (width b p), if hq : ¬p ≤ q.2 + 𝒮.p₁ then
            (if y ⟨q, hq⟩ = true then if e = q.1 then (2 : ℝ) ^ (q.2 : ℕ) / 2 ^ p else 0 else 0) else 0 := by
          exact Fintype.sum_of_injective (fun j : 𝒮.bits.J => j.1) Subtype.val_injective _ _
            (fun q hq => dif_neg fun h => hq ⟨⟨q, h⟩, rfl⟩) fun j => by rw [dif_pos j.2]; rfl
      _ = ∑ i : Fin (width b p), if hi : ¬p ≤ i + 𝒮.p₁ then
            (if y ⟨(e, i), hi⟩ = true then (2 : ℝ) ^ (i : ℕ) / 2 ^ p else 0) else 0 := by
          rw [Fintype.sum_prod_type, sum_eq_single e]
          · simp only [if_true]
          · intro e' _ he
            refine sum_eq_zero fun i _ => ?_
            split_ifs with h6 h7 h8
            · rfl
            · exact absurd h8.symm he
            · rfl
            · rfl
          · exact fun h => absurd (mem_univ _) h
  simp only [h3]
  refine (digitNorm_linear_le 𝒮.bits.one_le_R c).trans ?_
  -- every low digit contributes at most `2^{ballCard R + 1 - p₂}`, and only the digits of the term contribute
  have h4 (j : 𝒮.bits.J) : 𝒮.bits.R j * ‖c j‖ ≤ if j.1.1.1.1.1 =
      Z then 2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₂ else 0 := by
    split_ifs with hj
    · have h5 : ‖c j‖ ≤ 2 ^ (ballCard R + 1) * (2 ^ (j.1.2 : ℕ) / 2 ^ p) :=
        norm_hamTerm_le (by positivity) (fun e => by
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
          · rw [abs_zero]; positivity) Z
      have h6 : (𝒮.bits.R j : ℝ) = 2 ^ (p - j.1.2 - 𝒮.p₂) := rfl
      have h7 := j.2
      have h8 := 𝒮.p₂_le
      have h9 : (2 : ℝ) ^ p = 2 ^ (p - j.1.2 - 𝒮.p₂) * 2 ^ (j.1.2 : ℕ) * 2 ^ 𝒮.p₂ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc 𝒮.bits.R j * ‖c j‖ ≤ 2 ^ (p - j.1.2 - 𝒮.p₂) *
          (2 ^ (ballCard R + 1) * (2 ^ (j.1.2 : ℕ) / 2 ^ p)) := by
            rw [h6]
            exact mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₂ := by
            rw [h9]
            field_simp
    · have h5 : c j = 0 := (hamTerm_congr fun e he => if_neg fun h => hj (by rw [← h]; exact he)).trans
        (hamTerm_zero Z)
      rw [h5, norm_zero, mul_zero]
  have h5 : #{j : 𝒮.bits.J | j.1.1.1.1.1 = Z} ≤ 2 ^ (2 * ballCard R + 1) * p := by
    calc #{j : 𝒮.bits.J | j.1.1.1.1.1 = Z} ≤ #(({e : HamEntry L R | e.1.1.1 = Z} : Finset _) ×ˢ range p) :=
          card_le_card_of_injOn (fun j => (j.1.1, (j.1.2 : ℕ))) (fun j hj => by
            refine mem_coe.mpr (mem_product.mpr
                ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hj)).2⟩, ?_⟩)
            have := j.2
            exact mem_range.mpr (by dsimp only; omega)) fun j _ j' _ h => by
              have h' : (j.1.1, (j.1.2 : ℕ)) = (j'.1.1, (j'.1.2 : ℕ)) := h
              exact Subtype.ext (Prod.ext (Prod.mk.inj h').1 (Fin.ext (Prod.mk.inj h').2))
      _ ≤ _ := by
          rw [card_product, card_range]
          exact Nat.mul_le_mul_right _ (card_entries_le Z)
  calc ∑ j, 𝒮.bits.R j * ‖c j‖ ≤ ∑ j : 𝒮.bits.J, if j.1.1.1.1.1 =
      Z then (2 : ℝ) ^ (ballCard R + 1) / 2 ^ 𝒮.p₂ else 0 :=
        sum_le_sum fun j _ => h4 j
    _ = #{j : 𝒮.bits.J | j.1.1.1.1.1 = Z} * (2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₂) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ (2 * ballCard R + 1) * p) * (2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₂) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by positivity)
    _ = lowBound R p 𝒮.p₂ := by
        rw [lowBound]
        ring

/-- **The Hamiltonian as a function of the input bits.** -/
def ham : InputHam 𝒮.bits 2 R (inputBound R b) (lowBound R p 𝒮.p₂) where
  H x := digitHam b p 𝒮.p₀ p (𝒮.digits x)
  loc Z x x' hx := digitTerm_congr fun e he i _ => by rw [digits_congr hx (he ▸ e.site_mem)]
  empty x := digitTerm_empty _
  low Z u := 𝒮.digitNorm_low_le Z u

/-- **The rounded Hamiltonian** uses only the digits of weight at least `2^{-p₀}`. -/
def rounded (x : 𝒮.bits.Cfg) : Interaction L 2 R (inputBound R b) := digitHam b p 𝒮.p₀ 𝒮.p₀ (𝒮.digits x)

/-! ### The rounded Hamiltonian -/

theorem ham_term (x : 𝒮.bits.Cfg) (Z : Finset (Site L)) :
    (𝒮.ham.H x).term Z = digitTerm b p 𝒮.p₀ p (𝒮.digits x) Z := rfl

theorem rounded_term (x : 𝒮.bits.Cfg) (Z : Finset (Site L)) :
    (𝒮.rounded x).term Z = digitTerm b p 𝒮.p₀ 𝒮.p₀ (𝒮.digits x) Z := rfl

theorem rounded_term_empty (x : 𝒮.bits.Cfg) : (𝒮.rounded x).term ∅ = 0 := digitTerm_empty _

/-- **The rounding error**, for every local term. -/
theorem norm_rounded_sub_le (x : 𝒮.bits.Cfg) (Z : Finset (Site L)) :
    ‖(𝒮.rounded x).term Z - (𝒮.ham.H x).term Z‖ ≤ 2 ^ (ballCard R + 1) / 2 ^ 𝒮.p₀ := by
  rw [rounded_term, ham_term]
  rcases le_total 𝒮.p₀ p with h | h
  · rw [norm_sub_rev]
    exact norm_digitTerm_sub_le h _ Z
  · -- there are no digits of smaller weight
    have h1 : digitTerm b p 𝒮.p₀ 𝒮.p₀ (𝒮.digits x) Z = digitTerm b p 𝒮.p₀ p (𝒮.digits x) Z := by
      rw [digitTerm, digitTerm]
      simp only [digitValue_of_le h]
    rw [h1, sub_self, norm_zero]
    positivity

/-- **The rounded Hamiltonian is a function of few bits.** The term on `Z` depends only on the digits of its
own entries of weight at least `2^{-p₀}`. -/
theorem rounded_term_congr {x x' : 𝒮.bits.Cfg} {Z : Finset (Site L)}
    (h : ∀ e : HamEntry L R, e.1.1.1 = Z →
      ∀ i : Fin (width b p), p ≤ i + 𝒮.p₀ → 𝒮.digits x e i = 𝒮.digits x' e i) :
    (𝒮.rounded x).term Z = (𝒮.rounded x').term Z :=
  digitTerm_congr fun e he i hi => h e he i (hi.elim id id)

/-- A term of the rounded Hamiltonian takes only finitely many values. The bound for their number depends
only on `R`, `b` and `p₀`. -/
theorem ncard_rounded_term_le (Z : Finset (Site L)) :
    (Set.range fun x => (𝒮.rounded x).term Z).ncard ≤
      2 ^ (2 ^ (2 * ballCard R + 1) * (𝒮.p₀ + ⌈b⌉₊ + 2)) := by
  classical
  -- the digits that matter
  let E := {e : HamEntry L R // e ∈ ({e : HamEntry L R | e.1.1.1 = Z} : Finset _)}
  let φ : 𝒮.bits.Cfg → (E × Fin (𝒮.p₀ + ⌈b⌉₊ + 2) → Bool) := fun x q =>
    if h : width b p - 1 - q.2 < width b p ∧ p ≤ width b p - 1 - q.2 + 𝒮.p₀ then
      𝒮.digits x q.1.1 ⟨width b p - 1 - q.2, h.1⟩ else false
  have h1 (x x' : 𝒮.bits.Cfg) (h : φ x = φ x') : (𝒮.rounded x).term Z = (𝒮.rounded x').term Z :=
    𝒮.rounded_term_congr fun e he i hi => by
      have h2 := i.isLt
      have hw : width b p = p + ⌈b⌉₊ + 2 := rfl
      have h3 : width b p - 1 - i < 𝒮.p₀ + ⌈b⌉₊ + 2 := by omega
      have h4 : width b p - 1 - (width b p - 1 - i) = i := by omega
      have h5 := congrFun h (⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩, ⟨width b p - 1 - i, h3⟩)
      simp only [φ, h4] at h5
      rwa [dif_pos ⟨h2, hi⟩, dif_pos ⟨h2, hi⟩] at h5
  have h2 : (Set.range fun x => (𝒮.rounded x).term Z) ⊆
      (fun y => Function.extend φ (fun x => (𝒮.rounded x).term Z) 0 y) '' Set.univ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, trivial, Function.FactorsThrough.extend_apply (fun x x' h => h1 x x' h) 0 x⟩
  refine (Set.ncard_le_ncard h2 (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin,
    Fintype.card_coe]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (card_entries_le Z))

/-- The rounded Hamiltonian does not depend on the low digits. -/
theorem rounded_term_congr_fst {x x' : 𝒮.bits.Cfg} {Z : Finset (Site L)}
    (h : ∀ i, 𝒮.bits.posI i ∈ Z → x.1 i = x'.1 i) : (𝒮.rounded x).term Z = (𝒮.rounded x').term Z :=
  𝒮.rounded_term_congr fun e he i hi => by
    have h1 : p ≤ i + 𝒮.p₁ := hi.trans (Nat.add_le_add_left 𝒮.p₀_le _)
    rw [digits_of_le h1, digits_of_le h1]
    exact h (.inr ⟨(e, i), h1⟩) (he ▸ e.site_mem)

theorem rounded_eq_of_fst {x x' : 𝒮.bits.Cfg} (h : x.1 = x'.1) : 𝒮.rounded x = 𝒮.rounded x' := by
  have h1 : (𝒮.rounded x).term = (𝒮.rounded x').term :=
    funext fun Z => 𝒮.rounded_term_congr_fst fun i _ => by rw [h]
  cases hx : 𝒮.rounded x
  cases hx' : 𝒮.rounded x'
  rw [hx, hx'] at h1
  congr

/-! ### The inputs that occur -/

/-- The input contains the digits of the interaction `H`, exactly. -/
def IsInput (H : Interaction L 2 R b) (x : 𝒮.bits.Cfg) : Prop :=
  H.term ∅ = 0 ∧ ∀ e : HamEntry L R, digitValue p p (𝒮.digits x e) = Entry.value (k := 0) H 0 (.inl e.1, e.2)

/-- **The inputs that occur**: the digits of a Hamiltonian with the bound `b`, and any label. -/
def valid : Set 𝒮.bits.Cfg := {x | ∃ H, 𝒮.IsInput H x}

variable {𝒮}

/-- For the inputs that occur, the Hamiltonian is the given one. -/
theorem IsInput.term_eq {H : Interaction L 2 R b} {x : 𝒮.bits.Cfg} (h : 𝒮.IsInput H x) :
    (𝒮.ham.H x).term = H.term := funext fun Z => digitTerm_eq_term 𝒮.le_p₀ h.1 h.2 Z

theorem IsInput.energy_eq {H : Interaction L 2 R b} {x : 𝒮.bits.Cfg} (h : 𝒮.IsInput H x) :
    (𝒮.ham.H x).energy = H.energy := by rw [Interaction.energy, Interaction.energy, h.term_eq]

/-- For the inputs that occur, the norms at a site are bounded by `b`. -/
theorem IsInput.strength_le {H : Interaction L 2 R b} {x : 𝒮.bits.Cfg} (h : 𝒮.IsInput H x) (i : Site L) :
    ∑ Z with i ∈ Z, ‖(𝒮.ham.H x).term Z‖ ≤ b := by
  rw [h.term_eq]
  exact H.strength i

/-- Whether an input occurs does not depend on the label. -/
theorem IsInput.congr {H : Interaction L 2 R b} {x x' : 𝒮.bits.Cfg} (h : 𝒮.IsInput H x)
    (hx : 𝒮.digits x' = 𝒮.digits x) : 𝒮.IsInput H x' := ⟨h.1, fun e => by rw [hx]; exact h.2 e⟩

/-! ### The number of bits in a patch -/

open scoped Classical in
/-- The number of entries with a given position. -/
theorem card_site_le (y : Site L) : #{e : HamEntry L R | e.site = y} ≤ 2 ^ (3 * ballCard R + 1) := by
  calc #{e : HamEntry L R | e.site = y}
      ≤ #(({Z : Finset (Site L) | y ∈ Z ∧ DiamLE Z R} : Finset _).biUnion fun Z =>
          {e : HamEntry L R | e.1.1.1 = Z}) :=
        card_le_card fun e he => by
          have h1 : e.site = y := (mem_filter.mp he).2
          refine mem_biUnion.mpr ⟨e.1.1.1, mem_filter.mpr ⟨mem_univ _, h1 ▸ e.site_mem, e.1.1.2.2⟩, ?_⟩
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    _ ≤ #({Z : Finset (Site L) | y ∈ Z ∧ DiamLE Z R} : Finset _) * 2 ^ (2 * ballCard R + 1) :=
        card_biUnion_le_card_mul _ _ _ fun Z _ => card_entries_le Z
    _ ≤ 2 ^ ballCard R * 2 ^ (2 * ballCard R + 1) := Nat.mul_le_mul_right _ (Rounding.card_sets_le R y)
    _ = 2 ^ (3 * ballCard R + 1) := by rw [← pow_add]; congr 1; ring

/-- **The number of table bits** at the sites of a set, if every site has at most `c` digits of the label.
-/
theorem card_bitsAt_le {c : ℕ} (hc : ∀ y, #{f | 𝒮.posLabel f = y} ≤ c) (Q : Finset (Site L)) :
    #(𝒮.bits.bitsAt Q) ≤ #Q * (c + 2 ^ (3 * ballCard R + 1) * (𝒮.p₁ + ⌈b⌉₊ + 2)) := by
  classical
  have h1 : #(𝒮.bits.bitsAt Q) ≤ #(Q.biUnion fun y => (({f | 𝒮.posLabel f = y} : Finset (Fin 𝒮.d)).disjSum
      (({e : HamEntry L R | e.site = y} : Finset _) ×ˢ Ico (p - 𝒮.p₁) (width b p)))) := by
    refine card_le_card_of_injOn (fun i => Sum.map id (fun q => (q.1.1, (q.1.2 : ℕ))) i) (fun i hi => ?_)
      fun i _ j _ hij => ?_
    · have h2 : 𝒮.bits.posI i ∈ Q := (mem_filter.mp (mem_coe.mp hi)).2
      refine mem_coe.mpr (mem_biUnion.mpr ⟨_, h2, ?_⟩)
      rcases i with f | q
      · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      · have h3 := q.2
        exact inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩,
          mem_Ico.mpr ⟨by dsimp only; omega, q.1.2.isLt⟩⟩)
    · rcases i with f | q <;> rcases j with g | r
      · exact congrArg Sum.inl (Sum.inl.inj hij)
      · exact absurd hij Sum.inl_ne_inr
      · exact absurd hij Sum.inr_ne_inl
      · have h3 : (q.1.1, (q.1.2 : ℕ)) = (r.1.1, (r.1.2 : ℕ)) := Sum.inr.inj hij
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (Prod.mk.inj h3).1 (Fin.ext (Prod.mk.inj h3).2)))
  refine h1.trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
  rw [card_disjSum, card_product, Nat.card_Ico]
  refine Nat.add_le_add (hc y) (Nat.mul_le_mul (card_site_le y) ?_)
  rw [width]
  omega

/-- **The number of low digits** at the sites of a set. -/
theorem card_digitsAt_le (Q : Finset (Site L)) :
    #(𝒮.bits.digitsAt Q) ≤ #Q * (2 ^ (3 * ballCard R + 1) * p) := by
  classical
  have h1 : #(𝒮.bits.digitsAt Q) ≤ #(Q.biUnion fun y =>
      ({e : HamEntry L R | e.site = y} : Finset _) ×ˢ range p) := by
    refine card_le_card_of_injOn (fun j => (j.1.1, (j.1.2 : ℕ))) (fun j hj => ?_) fun i _ j _ hij => ?_
    · have h2 : 𝒮.bits.posJ j ∈ Q := (mem_filter.mp (mem_coe.mp hj)).2
      have h3 := j.2
      refine mem_coe.mpr (mem_biUnion.mpr ⟨_, h2, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩⟩)
      exact mem_range.mpr (by dsimp only; omega)
    · have h3 : (i.1.1, (i.1.2 : ℕ)) = (j.1.1, (j.1.2 : ℕ)) := hij
      exact Subtype.ext (Prod.ext (Prod.mk.inj h3).1 (Fin.ext (Prod.mk.inj h3).2))
  refine h1.trans (card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
  rw [card_product, card_range]
  exact Nat.mul_le_mul_right _ (card_site_le y)

/-- The weights of the low digits. -/
theorem two_pow_le_weight (j : 𝒮.bits.J) : (2 : ℝ) ^ (𝒮.p₁ + 1 - 𝒮.p₂) ≤ 𝒮.bits.R j := by
  have h1 := j.2
  have h2 := 𝒮.p₂_le
  exact pow_le_pow_right₀ one_le_two (by omega)

variable (𝒮)

/-! ### The input bits in the memory -/

/-- **The input bits in the memory.** -/
def read (lay : Layout L R k (width b p)) (label : Fin 𝒮.d → ℕ) (m : Mem) : 𝒮.bits.Cfg :=
  (Sum.elim (fun f => m (label f)) fun q => m (lay.entry (.inl q.1.1.1, q.1.1.2) q.1.2),
    fun q => m (lay.entry (.inl q.1.1.1, q.1.1.2) q.1.2))

variable {𝒮}
variable {lay : Layout L R k (width b p)} {label : Fin 𝒮.d → ℕ} {m m' : Mem}

theorem digits_read (e : HamEntry L R) (i : Fin (width b p)) :
    𝒮.digits (𝒮.read lay label m) e i = m (lay.entry (.inl e.1, e.2) i) := by
  by_cases h : p ≤ i + 𝒮.p₁
  · rw [digits_of_le h]; rfl
  · rw [digits_of_not_le h]; rfl

theorem label_read (f : Fin 𝒮.d) : 𝒮.label (𝒮.read lay label m) f = if m (label f) then 1 else 0 := rfl

/-- The input bits in a memory that holds the data exactly. -/
theorem isInput_read {H : Interaction L 2 R b} {x : Fin k → Site L} {A : Op (Fin k) 2} (h0 : H.term ∅ = 0)
    (hm : Holds lay p 0 H x A m) : 𝒮.IsInput H (𝒮.read lay label m) := by
  refine ⟨h0, fun e => ?_⟩
  have h1 := hm.entry (.inl e.1, e.2)
  have h2 := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  rw [Mem.fixed_ofFn] at h2
  have h3 : 𝒮.digits (𝒮.read lay label m) e = fun i => m (lay.entry (.inl e.1, e.2) i) :=
    funext fun i => digits_read e i
  rw [h3, h2]
  rfl

theorem read_mem_valid {H : Interaction L 2 R b} {x : Fin k → Site L} {A : Op (Fin k) 2} (h0 : H.term ∅ = 0)
    (hm : Holds lay p 0 H x A m) : 𝒮.read lay label m ∈ 𝒮.valid := ⟨H, isInput_read h0 hm⟩

/-- The bits at the sites of `Q`, in the memory. -/
theorem read_congr (h : ∀ e i, m (lay.entry e i) = m' (lay.entry e i))
    (h' : ∀ f, m (label f) = m' (label f)) :
    𝒮.read lay label m = 𝒮.read lay label m' := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => h _ _)
  rcases i with f | q
  exacts [h' f, h _ _]

end InputShape

end LocalExpectations
