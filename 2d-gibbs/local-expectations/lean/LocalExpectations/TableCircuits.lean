import LocalExpectations.Acceptance
import LocalExpectations.DigitAlgebra
import LocalExpectations.FixedPoint

/-!
# Circuits for local computations

A local computation (`LocalSum` in LocalWords.lean) is a sum of `m` products of `N` scalar local functions.
Such a function depends on the table bits and on the low digits at a small set of sites. This file constructs
a circuit for it and counts the gates.

**One scalar local function** (`ScalarLetter.fixSize`). A function of the low digits `y` is a polynomial of
degree one in every digit, `f y = ∑ T ⊆ supp y, digitCoeff f T`. The digit norm says that the coefficient of
`T` is small like `1 / ∏ j ∈ T, R j`. So the sets `T` with more than `D` digits can be neglected
(`sum_large_digitCoeff_le`). There are at most `(b + 1) ^ D` other sets of `b` digits
(`card_small_subsets_le`). Their coefficients depend on the table bits only, and they are read from tables
with `2 ^ a` entries, where `a` is the number of the table bits. The entries of the tables are constants in
the circuit. Nothing has to be computed for them.

**Local sums.**
* `LocalSum.fixSize`: a local sum with an error of at most `2 ^ (-p)`. The cost is `12000 m (N + 1) 2 ^ a (b
  + 1) ^ D (n + α + D + 1) ^ 2`, where `n` is the number of digits after the point.
* `LocalSizes` collects the conditions on the sizes, for numbers of at most `2 ^ l`.
* `LocalSum.quotient`: the quotient `Re g / Re h` of two local sums, if `Re h ≥ 2 ^ (-k)`. The number of
  gates is at most `localCost`, and the number of digits after the point is `localDigits`.
  `LocalSizes.localCost_le` bounds the number of gates by a power of two.
* `LocalSum.exists_probability`: a quotient that approximates a probability, as a natural number `q ≤ 2 ^ n`
  divided by `2 ^ n`. This is the input for a step of the chain, `exists_step_routine`.
* `LocalSum.exists_mean`: a quotient in the format of the machine. This is the input for a query,
  `exists_query_program`.
* `LocalSum.exists_coin`: one coin whose bias is such a quotient, from uniform bits.

The namespace `TableCircuits` contains technical lemmas.
-/

noncomputable section
open Finset GibbsDepth

namespace LocalExpectations
open Source FixedPoint
variable {X κ κ' J I K : Type*} {S S' : Source X} {s t r w v n : ℕ}

/-! ### Large sets of digits -/

namespace TableCircuits

section Tail
variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] {R : J → ℝ} {f : (J → Bool) → E}

/-- One coefficient is bounded by the digit norm. -/
theorem norm_digitCoeff_le (hR : ∀ j, 1 ≤ R j) (T : Finset J) : ‖digitCoeff f T‖ ≤ digitNorm R f := by
  refine le_trans ?_ (single_le_sum (f := fun T => (∏ j ∈ T, R j) * ‖digitCoeff f T‖) (fun T _ => ?_)
    (mem_univ T))
  · refine le_mul_of_one_le_left (norm_nonneg _) ?_
    calc (1 : ℝ) = ∏ _j ∈ T, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ T, R j := prod_le_prod (fun _ _ => zero_le_one) fun j _ => hR j
  · exact mul_nonneg (prod_nonneg fun j _ => zero_le_one.trans (hR j)) (norm_nonneg _)

/-- **Large sets of digits do not matter.** If `R j ≥ r ≥ 1` for all digits, then the coefficients of all
sets with more than `D` digits add up to at most `digitNorm R f / r^(D+1)`. -/
theorem sum_large_digitCoeff_le {r : ℝ} (hr : 1 ≤ r) (hR : ∀ j, r ≤ R j) (D : ℕ) (𝒯 : Finset (Finset J))
    (h𝒯 : ∀ T ∈ 𝒯, D < #T) : ∑ T ∈ 𝒯, ‖digitCoeff f T‖ ≤ digitNorm R f / r ^ (D + 1) := by
  have hr0 : 0 < r := by linarith
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (sum_le_sum fun T hT => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ 𝒯) fun T _ _ =>
    mul_nonneg (prod_nonneg fun j _ => hr0.le.trans (hR j)) (norm_nonneg _))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc r ^ (D + 1) ≤ r ^ #T := pow_le_pow_right₀ hr (h𝒯 T hT)
    _ = ∏ _j ∈ T, r := by rw [prod_const]
    _ ≤ ∏ j ∈ T, R j := prod_le_prod (fun _ _ => hr0.le) fun j _ => hR j

end Tail

/-- The number of sets with at most `D` elements in a set with `b` elements. -/
theorem card_small_subsets_le {J : Type*} [DecidableEq J] (S : Finset J) (D : ℕ) :
    #(S.powerset.filter fun T => #T ≤ D) ≤ (#S + 1) ^ D := by
  induction D with
  | zero =>
    rw [pow_zero, card_le_one]
    intro T hT T' hT'
    rw [mem_filter, Nat.le_zero, card_eq_zero] at hT hT'
    rw [hT.2, hT'.2]
  | succ D ih =>
    -- a set with at most `D + 1` elements is a set with at most `D` elements, or one more element
    have h1 : (S.powerset.filter fun T => #T ≤ D + 1) ⊆
        ((S.powerset.filter fun T => #T ≤ D) ×ˢ insertNone S).image
          fun q => q.2.elim q.1 fun j => insert j q.1 := by
      intro T hT
      obtain ⟨hTS, hT'⟩ := mem_filter.mp hT
      rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · exact mem_image.mpr ⟨(∅, none), mem_product.mpr ⟨mem_filter.mpr ⟨hTS, by simp⟩, by simp⟩, rfl⟩
      · refine mem_image.mpr ⟨(T.erase j, some j), mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact mem_powerset.mpr ((erase_subset j T).trans (mem_powerset.mp hTS))
        · rw [card_erase_of_mem hj]
          omega
        · exact some_mem_insertNone.mpr (mem_powerset.mp hTS hj)
        · exact insert_erase hj
    calc _ ≤ _ := card_le_card h1
      _ ≤ _ := card_image_le
      _ = #(S.powerset.filter fun T => #T ≤ D) * (#S + 1) := by rw [card_product, card_insertNone]
      _ ≤ (#S + 1) ^ D * (#S + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

end TableCircuits

open TableCircuits

/-! ### One scalar local function -/

section Letter
variable {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A : ℝ}

/-- The bits that are read from tables, at the sites in `Q`. -/
def Bits.bitsAt (𝒳 : Bits L) (Q : Finset (Site L)) : Finset 𝒳.I := univ.filter fun i => 𝒳.posI i ∈ Q

/-- The low digits at the sites in `Q`. -/
def Bits.digitsAt (𝒳 : Bits L) (Q : Finset (Site L)) : Finset 𝒳.J := univ.filter fun j => 𝒳.posJ j ∈ Q

/-- The coefficient of a set of digits in a scalar local function. -/
def ScalarLetter.coeff (g : ScalarLetter 𝒳 ρ A) (u : 𝒳.I → Bool) (T : Finset 𝒳.J) : ℂ :=
  digitCoeff (fun y => g.fn (u, y)) T

/-- **The expansion of a scalar local function.** Only the digits at its patch occur. -/
theorem ScalarLetter.fn_eq_sum (g : ScalarLetter 𝒳 ρ A) (x : 𝒳.Cfg) : g.fn x =
    ∑ T ∈ (𝒳.digitsAt g.patch).powerset, if ∀ j ∈ T, x.2 j = true then g.coeff x.1 T else 0 := by
  have h1 : g.fn x = g.fn (x.1, fun j => x.2 j && decide (𝒳.posJ j ∈ g.patch)) :=
    g.loc _ _ ⟨fun _ _ => rfl, fun j hj => by simp [hj]⟩
  rw [h1, ← sum_digitCoeff (fun y => g.fn (x.1, y)), ← Finset.sum_filter]
  refine sum_congr (Finset.ext fun T => ?_) fun _ _ => rfl
  simp only [mem_powerset, mem_filter, Bits.digitsAt, subset_iff, mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun h => ⟨fun j hj => (h hj).2, fun j hj => (h hj).1⟩, fun h j hj => ⟨h.2 j hj, h.1 hj⟩⟩

theorem ScalarLetter.coeff_congr (g : ScalarLetter 𝒳 ρ A) {u u' : 𝒳.I → Bool}
    (h : ∀ i ∈ 𝒳.bitsAt g.patch, u i = u' i) (T : Finset 𝒳.J) : g.coeff u T = g.coeff u' T := by
  refine sum_congr rfl fun T' _ => ?_
  beta_reduce
  rw [g.loc (u, _) (u', _) ⟨fun i hi => h i (mem_filter.mpr ⟨mem_univ i, hi⟩), fun _ _ => rfl⟩]

theorem ScalarLetter.norm_coeff_le (g : ScalarLetter 𝒳 ρ A) (u : 𝒳.I → Bool) (T : Finset 𝒳.J) :
    ‖g.coeff u T‖ ≤ A := (norm_digitCoeff_le 𝒳.one_le_R T).trans (g.digits u)

/-- **One scalar local function.** Let `a` be the number of the table bits and `b` the number of the low
digits at its patch. If all products of more than `D` digits are neglected, then the values can be computed
from tables for the coefficients, with `n` binary digits after the point. The cost is `2 ^ a * (b + 1) ^ D`
up to small factors. -/
theorem ScalarLetter.fixSize (g : ScalarLetter 𝒳 ρ A) {a b α ϱ D : ℕ} (ha : #(𝒳.bitsAt g.patch) ≤ a)
    (hb : #(𝒳.digitsAt g.patch) ≤ b) (hA : A ≤ 2 ^ α) (hR : ∀ j, 2 ^ ϱ ≤ 𝒳.R j)
    (hw : (b + 1) ^ D * 2 ^ (n + (α + 2)) < 2 ^ w) {ι : X → 𝒳.Cfg} (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire)
    (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire) :
    FixSize S (2 ^ a * (b + 1) ^ D * (64 * w + D)) n
      (2 ^ α / 2 ^ (ϱ * (D + 1)) + (b + 1) ^ D * (2 * (1 / 2 ^ n))) fun x => g.fn (ι x) := by
  classical
  set 𝒯 := (𝒳.digitsAt g.patch).powerset.filter fun T => #T ≤ D with h𝒯
  have hc𝒯 : #𝒯 ≤ (b + 1) ^ D := (card_small_subsets_le _ D).trans (Nat.pow_le_pow_left (by omega) D)
  have h0A (u T) : ‖g.coeff u T‖ ≤ 2 ^ α := (g.norm_coeff_le u T).trans hA
  have hround (u T b) : |roundC n (g.coeff u T) b| < 2 ^ (n + (α + 2)) := abs_roundC_lt (h0A u T) b
  have hw' : 2 ^ (n + (α + 2)) ≤ 2 ^ w := by
    refine le_trans ?_ hw.le
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
  have hwz : (2 : ℤ) ^ (n + (α + 2)) ≤ 2 ^ w := by exact_mod_cast hw'
  refine ⟨fun x b => ∑ T ∈ 𝒯, if ∀ j ∈ T, (ι x).2 j = true then roundC n (g.coeff (ι x).1 T) b else 0,
    ?_, fun x => ?_⟩
  · -- the cost
    have h1 : ∀ T ∈ 𝒯, IntsSize S (D + (2 * (6 * w * 2 ^ a) + 4 * w)) fun x b =>
        if ∀ j ∈ T, (ι x).2 j = true then roundC n (g.coeff (ι x).1 T) b else 0 := fun T hT => by
      have h2 := BitSize.forall_mem T (fun _ b => b) (HasSize.of_mem (F := fun x j => (ι x).2 j) hJ)
      refine HasSize.mono (BitSize.share h2 (t := 2 * (6 * w * 2 ^ a) + 4 * w) fun S₁ h₁ hc => ?_)
        (by have := (mem_filter.mp hT).2; omega)
      have h3 := IntsSize.of_forall (S := S₁) (a := fun x b =>
        if ∀ j ∈ T, (ι x).2 j = true then roundC n (g.coeff (ι x).1 T) b else 0)
        (s := fun _ => 6 * w * 2 ^ a + 2 * w) fun b => ?_
      · refine HasSize.mono h3 (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
        ring
      · have h4 := IntSize.table_finset (S := S₁) (w := w) (𝒳.bitsAt g.patch) (u := fun x => (ι x).1)
          (fun i _ => wire_subset h₁ (hI i)) (fun u => roundC n (g.coeff u T) b)
          (fun u u' hu => by beta_reduce; rw [g.coeff_congr hu T]) fun u => (hround u T b).trans_le hwz
        have h5 := IntSize.ite_zero (w := w) (BitSize.of_mem hc) h4 fun x => (hround _ T b).trans_le hwz
        refine (h5.congr fun x => ?_).mono ?_
        · simp
        · have h6 : 6 * w * 2 ^ #(𝒳.bitsAt g.patch) ≤ 6 * w * 2 ^ a :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha)
          beta_reduce
          omega
    have h7 := IntsSize.sum (w := w) 𝒯 h1 fun x b => ?_
    · refine HasSize.mono h7 ?_
      rw [Finset.sum_const, smul_eq_mul, Fintype.card_bool]
      have h8 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have h9 : 1 ≤ (b + 1) ^ D := Nat.one_le_pow _ _ (by omega)
      calc #𝒯 * (D + (2 * (6 * w * 2 ^ a) + 4 * w)) + 2 * (#𝒯 * (10 * w) + 14 * w)
          ≤ (b + 1) ^ D * (D + (2 * (6 * w * 2 ^ a) + 4 * w)) +
            2 * ((b + 1) ^ D * (10 * w) + 14 * w) := by gcongr
        _ ≤ (b + 1) ^ D * (2 ^ a * D + (2 * (6 * w * 2 ^ a) + 2 ^ a * (4 * w))) +
            2 * ((b + 1) ^ D * (2 ^ a * (10 * w)) + (b + 1) ^ D * (2 ^ a * (14 * w))) := by
          have e1 : D ≤ 2 ^ a * D := Nat.le_mul_of_pos_left _ h8
          have e2 : 4 * w ≤ 2 ^ a * (4 * w) := Nat.le_mul_of_pos_left _ h8
          have e3 : 10 * w ≤ 2 ^ a * (10 * w) := Nat.le_mul_of_pos_left _ h8
          have e4 : 14 * w ≤ (b + 1) ^ D * (2 ^ a * (14 * w)) :=
            (Nat.le_mul_of_pos_left _ h8).trans (Nat.le_mul_of_pos_left _ h9)
          gcongr
        _ = 2 ^ a * (b + 1) ^ D * (64 * w + D) := by ring
    · have h2 : ∀ T ∈ 𝒯, |if ∀ j ∈ T, (ι x).2 j = true then roundC n (g.coeff (ι x).1 T) b else 0| ≤
          2 ^ (n + (α + 2)) := fun T _ => by
        split_ifs
        · exact (hround _ T b).le
        · rw [abs_zero]; positivity
      refine (sum_le_card_nsmul _ _ _ h2).trans_lt ?_
      rw [nsmul_eq_mul]
      have h3 : #𝒯 * 2 ^ (n + (α + 2)) < 2 ^ w := (Nat.mul_le_mul_right _ hc𝒯).trans_lt hw
      exact_mod_cast h3
  · -- the error
    beta_reduce
    rw [fixC_sum, g.fn_eq_sum (ι x), ← Finset.sum_filter_add_sum_filter_not _ (fun T => #T ≤ D), ← h𝒯,
      add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hr : (1 : ℝ) ≤ 2 ^ ϱ := one_le_pow₀ one_le_two
      have h1 := sum_large_digitCoeff_le (f := fun y => g.fn ((ι x).1, y)) hr hR D
        ((𝒳.digitsAt g.patch).powerset.filter fun T => ¬#T ≤ D) fun T hT => not_le.mp (mem_filter.mp hT).2
      refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun T _ => ?_) (h1.trans ?_))
      · split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      · rw [← pow_mul]
        exact div_le_div_of_nonneg_right ((g.digits _).trans hA) (by positivity)
    · refine (norm_sum_le _ _).trans (le_trans (sum_le_card_nsmul _ _ (2 * (1 / 2 ^ n)) fun T _ => ?_) ?_)
      · rw [fixC_ite]
        split_ifs
        · exact norm_sub_roundC_le n _
        · rw [sub_zero, norm_zero]; positivity
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hc𝒯

end Letter

/-! ### Local sums -/

namespace TableCircuits

/-- The cost of a local sum, for the proof of `LocalSum.fixSize`. -/
theorem cost_aux {m N M n α D μ w c : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (hn : 4 ≤ n) (hμ : μ ≤ n)
    (hw : w ≤ 2 * n + α) (hc : c = M * (64 * w + D)) :
    m * ((N + 1) * (c + 2700 * (n + 3) ^ 2)) + 2 * (m * (10 * (n + 2 + (μ + 1))) + 14 * (n + 2 + (μ + 1))) ≤
      12000 * (m * (N + 1) * M * (n + α + D + 1) ^ 2) := by
  set W := n + α + D + 1 with hW
  have hW1 : 1 ≤ W := by omega
  have h1 : c ≤ M * (129 * W ^ 2) := by
    rw [hc]
    refine Nat.mul_le_mul_left M ?_
    have : 64 * w + D ≤ 129 * W := by omega
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W))
  have h2 : 2700 * (n + 3) ^ 2 ≤ M * (10800 * W ^ 2) := by
    have h3 : (n + 3) ^ 2 ≤ (2 * W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 2700 * (n + 3) ^ 2 ≤ 2700 * (2 * W) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = 10800 * W ^ 2 := by ring
      _ ≤ M * (10800 * W ^ 2) := Nat.le_mul_of_pos_left _ hM
  have h4 : 2 * (m * (10 * (n + 2 + (μ + 1))) + 14 * (n + 2 + (μ + 1))) ≤
      m * ((N + 1) * (M * (144 * W ^ 2))) := by
    have h5 : n + 2 + (μ + 1) ≤ 3 * W := by omega
    calc 2 * (m * (10 * (n + 2 + (μ + 1))) + 14 * (n + 2 + (μ + 1)))
        ≤ 2 * (m * (10 * (3 * W)) + m * (14 * (3 * W))) := by
          have h6 : 14 * (n + 2 + (μ + 1)) ≤ m * (14 * (3 * W)) :=
            (Nat.mul_le_mul_left 14 h5).trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = m * (144 * W) := by ring
      _ ≤ m * (144 * W ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W))
      _ ≤ m * ((N + 1) * (M * (144 * W ^ 2))) := Nat.mul_le_mul_left _
          ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_mul_of_pos_left _ (by omega)))
  calc _ ≤ m * ((N + 1) * (M * (129 * W ^ 2) + M * (10800 * W ^ 2))) +
        m * ((N + 1) * (M * (144 * W ^ 2))) := by gcongr
    _ = 11073 * (m * (N + 1) * M * W ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end TableCircuits

/-- **The circuit for a local computation.** Let `f` be a sum of `m` products of `N` scalar local functions.
Every set of diameter at most `ρ` contains the positions of at most `a` table bits and of at most `b` low
digits. The low digits have weights of at least `2 ^ ϱ`. Then `f` can be computed with an error of at most
`2 ^ (-p)`, at the cost `12000 * m * (N + 1) * 2 ^ a * (b + 1) ^ D * (n + α + D + 1) ^ 2`. Here `D` is the
number of low digits that matter together, and `n` is the number of binary digits after the point. -/
theorem LocalSum.fixSize {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A P : ℝ} {m N : ℕ} {f : 𝒳.Cfg → ℂ}
    (hf : LocalSum 𝒳 ρ A P m N f) {a b α β γ μ ν ϱ D p n : ℕ}
    (ha : ∀ Q, DiamLE Q ρ → #(𝒳.bitsAt Q) ≤ a) (hb : ∀ Q, DiamLE Q ρ → #(𝒳.digitsAt Q) ≤ b)
    (hA : A ≤ 2 ^ α) (hP : P ≤ 2 ^ γ) (hm : m ≤ 2 ^ μ) (hN : N + 1 ≤ 2 ^ ν) (hβ : b + 1 ≤ 2 ^ β)
    (hR : ∀ j, 2 ^ ϱ ≤ 𝒳.R j) (hD : p + α + γ + μ + ν + 3 ≤ ϱ * (D + 1)) (hn : p + γ + μ + ν + β * D + 4 ≤ n)
    {ι : X → 𝒳.Cfg} (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire) :
    FixSize S (12000 * (m * (N + 1) * (2 ^ a * (b + 1) ^ D) * (n + α + D + 1) ^ 2)) n (1 / 2 ^ p)
      fun x => f (ι x) := by
  classical
  obtain ⟨c, F, hc, hfx⟩ := hf
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine ((FixSize.zero S n).congr fun x => ?_).mono (Nat.zero_le _) (by positivity)
    rw [hfx]; simp
  set q := p + γ + μ + ν + 2 with hq
  set w := n + α + 3 + β * D with hw
  set δ : ℝ := 1 / 2 ^ q with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hbD : (b + 1) ^ D ≤ 2 ^ (β * D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hβ D
  -- the letters
  have hrat (k l : ℕ) (h : k + q + 1 ≤ l) : (2 : ℝ) ^ k / 2 ^ l ≤ δ / 2 := by
    rw [hδ, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hn2 : 2 * (1 / 2 ^ n : ℝ) ≤ δ / 2 := by
    have := hrat 1 n (by omega)
    rwa [pow_one, div_eq_mul_one_div] at this
  have hletter (i : Fin m) (j : Fin N) :
      FixSize S (2 ^ a * (b + 1) ^ D * (64 * w + D)) n δ fun x => (F i j).fn (ι x) := by
    refine ((F i j).fixSize (n := n) (w := w) (ha _ (F i j).diam) (hb _ (F i j).diam) hA hR ?_ hI hJ).mono
        le_rfl ?_
    · calc (b + 1) ^ D * 2 ^ (n + (α + 2)) ≤ 2 ^ (β * D) * 2 ^ (n + (α + 2)) := Nat.mul_le_mul_right _ hbD
        _ = 2 ^ (β * D + (n + (α + 2))) := (pow_add _ _ _).symm
        _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have h1 := hrat α (ϱ * (D + 1)) (by omega)
      have h2 : ((b : ℝ) + 1) ^ D * (2 * (1 / 2 ^ n)) ≤ δ / 2 := by
        have h3 : ((b : ℝ) + 1) ^ D ≤ 2 ^ (β * D) := by exact_mod_cast hbD
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
        have h4 := hrat (β * D + 1) n (by omega)
        rw [pow_succ, div_eq_mul_one_div] at h4
        linarith
      linarith
  -- one product
  have hγ : (0 : ℝ) < 2 ^ γ := by positivity
  have hc1 (i : Fin m) : ‖c i / 2 ^ γ‖ ≤ 1 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_one hγ]
    exact (hc i).trans hP
  let g : Fin m → ℕ → X → ℂ := fun i j x =>
    j.casesOn (c i / 2 ^ γ) fun j => if h : j < N then (F i ⟨j, h⟩).fn (ι x) else 1
  have hg0 (i x) : g i 0 x = c i / 2 ^ γ := rfl
  have hg1 (i x) (j : Fin N) : g i (j + 1) x = (F i j).fn (ι x) := dif_pos j.2
  have hgprod (i x) : ∏ j ∈ range (N + 1), g i j x = c i / 2 ^ γ * ∏ j, (F i j).fn (ι x) := by
    rw [Finset.prod_range_succ', hg0, mul_comm, Finset.prod_range]
    exact congrArg _ (prod_congr rfl fun j _ => hg1 i x j)
  have hgn (i) : ∀ j < N + 1, ∀ x, ‖g i j x‖ ≤ 1 := fun j hj x => by
    rcases j with _ | j
    · exact hc1 i
    · rw [hg1 i x ⟨j, by omega⟩]
      exact (F i _).norm_le _
  have hεN : ((N + 1 : ℕ) : ℝ) * (2 * δ + 2 * (1 / 2 ^ n)) ≤ 1 / 2 ^ (p + γ + μ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ ν := by exact_mod_cast hN
    have h2 : 2 * δ + 2 * (1 / 2 ^ n) ≤ 2 ^ 2 * δ := by linarith
    calc _ ≤ (2 : ℝ) ^ ν * (2 ^ 2 * δ) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 2 ^ (p + γ + μ) := by
        rw [hδ, show q = p + γ + μ + (ν + 2) by omega, pow_add _ (p + γ + μ), pow_add _ ν]
        field_simp
  have hterm (i : Fin m) : FixSize S ((N + 1) * (2 ^ a * (b + 1) ^ D * (64 * w + D) + 2700 * (n + 3) ^ 2)) n
      (1 / 2 ^ (p + γ + μ)) fun x => c i / 2 ^ γ * ∏ j, (F i j).fn (ι x) := by
    refine ((FixSize.prod (S := S) (n := n) (δ := δ) (f := g i)
      (s := fun _ => 2 ^ a * (b + 1) ^ D * (64 * w + D)) (N + 1) (fun j hj => ?_) hδ0 (hεN.trans ?_)
      (hgn i)).congr fun x => (hgprod i x).symm).mono ?_ hεN
    · rcases j with _ | j
      · exact ((FixSize.const S n (c i / 2 ^ γ)).congr fun x => hg0 i x).mono (Nat.zero_le _) (by linarith)
      · exact (hletter i ⟨j, by omega⟩).congr fun x => hg1 i x ⟨j, by omega⟩
    · rw [div_le_one (by positivity)]
      exact one_le_pow₀ one_le_two
    · rw [Finset.sum_const, card_range, smul_eq_mul]
  -- the sum
  have hsum := FixSize.sum (v := μ + 1) (univ : Finset (Fin m)) (fun i _ => hterm i) (by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two) (fun i _ x => by
      rw [norm_mul, norm_prod]
      exact mul_le_one₀ (hc1 i) (prod_nonneg fun _ _ => norm_nonneg _)
        (prod_le_one (fun _ _ => norm_nonneg _) fun j _ => (F i j).norm_le _)) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hm.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine ((hsum.two_pow_mul γ).congr fun x => ?_).mono ?_ ?_
  · rw [hfx, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_div_cancel₀]
    exact_mod_cast hγ.ne'
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact cost_aux hm0 (Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by omega))) (by omega) (by omega)
      (by omega) rfl
  · rw [Finset.card_univ, Fintype.card_fin]
    have h1 : (m : ℝ) ≤ 2 ^ μ := by exact_mod_cast hm
    calc (2 : ℝ) ^ γ * (m * (1 / 2 ^ (p + γ + μ))) ≤ 2 ^ γ * (2 ^ μ * (1 / 2 ^ (p + γ + μ))) := by gcongr
      _ = 1 / 2 ^ p := by
        rw [pow_add, pow_add]
        field_simp

/-! ### Quotients of local sums -/

section Quotients
variable {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A P : ℝ} {m N : ℕ} {f g h : 𝒳.Cfg → ℂ}

theorem LocalSum.norm_le (hf : LocalSum 𝒳 ρ A P m N f) (x : 𝒳.Cfg) : ‖f x‖ ≤ m * P := by
  obtain ⟨c, F, hc, hfx⟩ := hf
  rw [hfx]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ P fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _) fun j _ =>
      (F i j).norm_le x)).trans (hc i)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The sizes in a local computation.** Every set of diameter at most `ρ` contains the positions of at most
`a` table bits and of at most `b` low digits. All low digits have weights of at least `2 ^ ϱ`, and `D` is so
large that products of more than `D` digits do not matter if the error is `2 ^ (-p)`. The numbers `A`, `P`,
`m`, `N + 1` and `b + 1` are at most `2 ^ l`. The number `l` itself enters the cost only in a polynomial
factor. -/
structure LocalSizes {L : ℕ} (𝒳 : Bits L) (ρ : ℕ) (A P : ℝ) (m N a b D l ϱ p : ℕ) : Prop where
  bits : ∀ Q, DiamLE Q ρ → #(𝒳.bitsAt Q) ≤ a
  digits : ∀ Q, DiamLE Q ρ → #(𝒳.digitsAt Q) ≤ b
  A_le : A ≤ 2 ^ l
  P_le : P ≤ 2 ^ l
  m_le : m ≤ 2 ^ l
  N_lt : N + 1 ≤ 2 ^ l
  b_lt : b + 1 ≤ 2 ^ l
  weight : ∀ j, 2 ^ ϱ ≤ 𝒳.R j
  order : p + 4 * l + 3 ≤ ϱ * (D + 1)

variable {a b D l ϱ p : ℕ}

/-- The circuit for a local computation, with the sizes in one place. -/
theorem LocalSum.fixSize_of_sizes (hf : LocalSum 𝒳 ρ A P m N f) (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ p)
    {ι : X → 𝒳.Cfg} (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire) :
    FixSize S (12000 * (m * (N + 1) * (2 ^ a * (b + 1) ^ D) * ((p + l + 2) * (D + 4)) ^ 2))
      (p + l * (D + 3) + 4) (1 / 2 ^ p) fun x => f (ι x) := by
  refine (hf.fixSize (D := D) (p := p) (n := p + l * (D + 3) + 4) hs.bits hs.digits hs.A_le hs.P_le hs.m_le
    hs.N_lt hs.b_lt hs.weight (by have := hs.order; omega) (by ring_nf; omega) hI hJ).mono ?_ le_rfl
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  nlinarith [Nat.zero_le (p * D)]

theorem TableCircuits.quotient_aux {k : ℕ} (hg : LocalSum 𝒳 ρ A P m N g) (hh : LocalSum 𝒳 ρ A P m N h)
    (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ (p + 2 * k + 3)) {ι : X → 𝒳.Cfg}
    (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire)
    (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re) (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re) :
    RealFixSize S (25000 * ((m + 1) * (N + 1) * (2 ^ a * (b + 1) ^ D) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2))
      (p + 2 * k + l * (D + 3) + 7) (3 / 4 * (1 / 2 ^ p)) fun x => (g (ι x)).re / (h (ι x)).re := by
  set δ : ℝ := 1 / 2 ^ (p + 2 * k + 3) with hδ
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  have hmP (f : 𝒳.Cfg → ℂ) (hf : LocalSum 𝒳 ρ A P m N f) (x : 𝒳.Cfg) : |(f x).re| + δ < 2 ^ (2 * l + 1) := by
    have h1 : (m : ℝ) * P ≤ 2 ^ l * 2 ^ l :=
      (mul_le_mul_of_nonneg_left hs.P_le (Nat.cast_nonneg m)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.m_le) (by positivity))
    have h2 := (Complex.abs_re_le_norm _).trans ((hf.norm_le x).trans h1)
    have h3 : (1 : ℝ) ≤ 2 ^ l * 2 ^ l :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
    have h4 : (2 : ℝ) ^ (2 * l + 1) = 2 * (2 ^ l * 2 ^ l) := by rw [pow_succ, two_mul, pow_add]; ring
    rw [h4]
    linarith
  have h2k : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have hq := RealFixSize.quotient (e := 2 * l + 1) (c := 1 / 2 ^ k) (B := 2 ^ k)
    (hg.fixSize_of_sizes hs hI hJ).re (hh.fixSize_of_sizes hs hI hJ).re h2k ?_ hh0 hgh
    (fun x => hmP g hg _) fun x => (add_le_add_left (le_abs_self _) _).trans_lt (hmP h hh _)
  · rw [show p + 2 * k + l * (D + 3) + 7 = p + 2 * k + 3 + l * (D + 3) + 4 by ring]
    refine hq.mono ?_ ?_
    · set M := 2 ^ a * (b + 1) ^ D with hM
      set W := (p + 2 * k + l + 5) * (D + 4) with hW
      have hM1 : 1 ≤ M := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by omega))
      have e1 : (p + 2 * k + 3 + l + 2) * (D + 4) = W := by rw [hW]; ring
      rw [e1]
      have h5 : p + 2 * k + 3 + l * (D + 3) + 4 + (2 * l + 1) + 1 ≤ 2 * W := by
        rw [hW]
        nlinarith [Nat.zero_le (p * D), Nat.zero_le (k * D), Nat.zero_le (l * D)]
      have h6 : 56 * (p + 2 * k + 3 + l * (D + 3) + 4 + (2 * l + 1) + 1) ^ 2 ≤
          224 * ((N + 1) * M * W ^ 2) := by
        calc _ ≤ 56 * (2 * W) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2)
          _ = 224 * (1 * 1 * W ^ 2) := by ring
          _ ≤ 224 * ((N + 1) * M * W ^ 2) := by gcongr; exact Nat.le_add_left 1 N
      calc _ ≤ 12000 * (m * (N + 1) * M * W ^ 2) + 12000 * (m * (N + 1) * M * W ^ 2) +
            224 * ((N + 1) * M * W ^ 2) := by gcongr
        _ ≤ 25000 * (m * ((N + 1) * M * W ^ 2)) + 25000 * ((N + 1) * M * W ^ 2) := by
          have e2 : m * (N + 1) * M * W ^ 2 = m * ((N + 1) * M * W ^ 2) := by ring
          rw [e2]
          omega
        _ = _ := by ring
    · have h7 : 2 * (1 + 2 ^ k) * δ / (1 / 2 ^ k) ≤ 1 / 2 ^ p / 2 := by
        have h8 : (1 : ℝ) + 2 ^ k ≤ 2 * 2 ^ k := by linarith [one_le_pow₀ (n := k) (one_le_two (α := ℝ))]
        calc 2 * (1 + 2 ^ k) * δ / (1 / 2 ^ k) ≤ 2 * (2 * 2 ^ k) * δ / (1 / 2 ^ k) := by gcongr
          _ = 1 / 2 ^ p / 2 := by
            rw [hδ, show p + 2 * k + 3 = p + k + k + 3 by ring, pow_add, pow_add, pow_add]
            field_simp
      have h9 : (1 : ℝ) / 2 ^ (p + 2 * k + 3 + l * (D + 3) + 4) ≤ 1 / 2 ^ p / 4 := by
        rw [div_div, show (2 : ℝ) ^ p * 4 = 2 ^ (p + 2) by rw [pow_add]; norm_num]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      linarith
  · rw [div_div, ← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

/-- **The quotient of two local computations**, `Re g / Re h`, if `Re h ≥ 2 ^ (-k)` and if the quotient is at
most `2 ^ k`. The error is at most `2 ^ (-p)`. -/
theorem LocalSum.quotient {k : ℕ} (hg : LocalSum 𝒳 ρ A P m N g) (hh : LocalSum 𝒳 ρ A P m N h)
    (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ (p + 2 * k + 3)) {ι : X → 𝒳.Cfg}
    (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire)
    (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re) (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re) :
    RealFixSize S (25000 * ((m + 1) * (N + 1) * (2 ^ a * (b + 1) ^ D) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2))
      (p + 2 * k + l * (D + 3) + 7) (1 / 2 ^ p) fun x => (g (ι x)).re / (h (ι x)).re :=
  (quotient_aux hg hh hs hI hJ hh0 hgh).mono le_rfl (by
    have h1 : (0 : ℝ) < 1 / 2 ^ p := by positivity
    linarith)

/-- The number of binary digits after the point, for quotients of local computations. -/
def localDigits (D l k p : ℕ) : ℕ := p + 2 * k + l * (D + 3) + 7

/-- **The number of gates** for quotients of local computations. -/
def localCost (m N a b D l k p : ℕ) : ℕ :=
  26000 * ((m + 1) * (N + 1) * (2 ^ a * (b + 1) ^ D) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2)

theorem TableCircuits.add_le_localCost (m N a b D l k p : ℕ) :
    25000 * ((m + 1) * (N + 1) * (2 ^ a * (b + 1) ^ D) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2) +
      500 * (localDigits D l k p + k + 2) ≤ localCost m N a b D l k p := by
  rw [localCost, localDigits]
  set M := 2 ^ a * (b + 1) ^ D with hM
  set W := (p + 2 * k + l + 5) * (D + 4) with hW
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by omega))
  have h5 : p + 2 * k + l * (D + 3) + 7 + k + 2 ≤ 2 * W ^ 2 := by
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by norm_num) W))
    rw [hW]
    nlinarith [Nat.zero_le (p * D), Nat.zero_le (k * D), Nat.zero_le (l * D)]
  have h6 : W ^ 2 ≤ (m + 1) * (N + 1) * M * W ^ 2 :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1)
  omega

/-- **The number of gates on a logarithmic scale.** The bound `2 ^ l` for the number of terms can be much
larger than the bound `2 ^ β` for the number of low digits at a patch. Only `β` is multiplied by `D` in the
exponent. -/
theorem LocalSizes.localCost_le {p' β : ℕ} (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ p') (hβ : b + 1 ≤ 2 ^ β)
    (k p : ℕ) :
    localCost m N a b D l k p ≤ 2 ^ (2 * l + a + β * D + 16) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2 := by
  have h1 : m + 1 ≤ 2 ^ (l + 1) := by
    have := hs.m_le
    have := Nat.two_pow_pos l
    rw [pow_succ]
    omega
  have h2 : (b + 1) ^ D ≤ 2 ^ (β * D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hβ D
  calc localCost m N a b D l k p
      ≤ 2 ^ 15 * (2 ^ (l + 1) * 2 ^ l * (2 ^ a * 2 ^ (β * D)) * ((p + 2 * k + l + 5) * (D + 4)) ^ 2) := by
        rw [localCost]
        have := hs.N_lt
        gcongr
        norm_num
    _ = _ := by
        rw [show 2 * l + a + β * D + 16 = 15 + (l + 1) + l + a + β * D by ring, pow_add _ _ (β * D),
          pow_add _ _ a, pow_add _ _ l, pow_add 2 15]
        ring

theorem TableCircuits.quotient_lt {k : ℕ} {ι : X → 𝒳.Cfg} (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re)
    (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re) (x : X) :
    |(g (ι x)).re / (h (ι x)).re| + 3 / 4 * (1 / 2 ^ p) < 2 ^ (k + 1) := by
  have h2k : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have hpos : 0 < (h (ι x)).re := h2k.trans_le (hh0 x)
  have h1 : |(g (ι x)).re / (h (ι x)).re| ≤ 2 ^ k := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hgh x
  have h4 : (1 : ℝ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  have h5 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rw [pow_succ]
  linarith

/-- **A probability from a quotient of two local computations**, for `Re h ≥ 2 ^ (-k)`. The result is a
natural number `q x ≤ 2 ^ n`. If the quotient is within `ε` of a number `y` in the unit interval, then `q x /
2 ^ n` is within `ε + 2 ^ (-p)` of `y`. This is the input of `exists_step_routine`. -/
theorem LocalSum.exists_probability {k : ℕ} (hg : LocalSum 𝒳 ρ A P m N g) (hh : LocalSum 𝒳 ρ A P m N h)
    (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ (p + 2 * k + 3)) {ι : X → 𝒳.Cfg}
    (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire)
    (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re) (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re) :
    ∃ q : X → ℕ, NatSize S (localCost m N a b D l k p) q ∧ (∀ x, q x ≤ 2 ^ localDigits D l k p) ∧
      ∀ x y, 0 ≤ y → y ≤ 1 →
        |(q x : ℝ) / 2 ^ localDigits D l k p - y| ≤ |(g (ι x)).re / (h (ι x)).re - y| + 1 / 2 ^ p := by
  obtain ⟨q, h1, h2, h3⟩ := (quotient_aux hg hh hs hI hJ hh0 hgh).exists_nat (e := k) (quotient_lt hh0 hgh)
  refine ⟨q, h1.mono (le_trans ?_ (add_le_localCost m N a b D l k p)), h2, fun x y hy0 hy1 => ?_⟩
  · rw [localDigits]
    omega
  · have h4 : (0 : ℝ) < 1 / 2 ^ p := by positivity
    exact (h3 x y hy0 hy1).trans (by linarith)

/-- **A quotient of two local computations in the format of the machine**, for `Re h ≥ 2 ^ (-k)`, if the
quotient has modulus at most `2 ^ k`. The result is a natural number `q x` with `n + k + 2` binary digits,
and the number `(q x - 2 ^ (n + k + 1)) / 2 ^ n` is within `2 ^ (-p)` of the quotient, see `Mem.fixed`. -/
theorem LocalSum.exists_mean {k : ℕ} (hg : LocalSum 𝒳 ρ A P m N g) (hh : LocalSum 𝒳 ρ A P m N h)
    (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ (p + 2 * k + 3)) {ι : X → 𝒳.Cfg}
    (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire)
    (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re) (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re) :
    ∃ q : X → ℕ, NatSize S (localCost m N a b D l k p) q ∧ (∀ x, q x < 2 ^ (localDigits D l k p + k + 2)) ∧
      ∀ x, |((q x : ℝ) - 2 ^ (localDigits D l k p + k + 1)) / 2 ^ localDigits D l k p -
        (g (ι x)).re / (h (ι x)).re| ≤ 1 / 2 ^ p := by
  obtain ⟨q, h1, h2, h3⟩ := (quotient_aux hg hh hs hI hJ hh0 hgh).exists_offset (e := k) (quotient_lt hh0 hgh)
  refine ⟨q, h1.mono (le_trans ?_ (add_le_localCost m N a b D l k p)), h2, fun x => ?_⟩
  · rw [localDigits]
    omega
  · rw [abs_sub_comm]
    have h4 : (0 : ℝ) < 1 / 2 ^ p := by positivity
    exact (h3 x).trans (by linarith)

end Quotients

/-! ### A coin with a given bias -/

namespace TableCircuits

theorem ofBits_injective (n : ℕ) : Function.Injective (Nat.ofBits : (Fin n → Bool) → ℕ) := fun u u' h => by
  funext i
  rw [← Nat.testBit_ofBits_lt u i i.2, h, Nat.testBit_ofBits_lt u' i i.2]

theorem card_ofBits_lt_le (n N : ℕ) : #(univ.filter fun u : Fin n → Bool => Nat.ofBits u < N) ≤ N := by
  classical
  rw [← card_image_of_injective _ (ofBits_injective n)]
  refine (card_le_card fun k hk => ?_).trans_eq (card_range N)
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (mem_filter.mp hu).2

/-- Exactly `N` of the `2 ^ n` strings of `n` bits are numbers below `N`. -/
theorem card_ofBits_lt {n N : ℕ} (hN : N ≤ 2 ^ n) :
    #(univ.filter fun u : Fin n → Bool => Nat.ofBits u < N) = N := by
  classical
  refine le_antisymm (card_ofBits_lt_le n N) ?_
  rw [← card_image_of_injective _ (ofBits_injective n)]
  refine (card_range N).symm.le.trans (card_le_card fun k hk => ?_)
  have hk' := mem_range.mp hk
  have h1 : Nat.ofBits (fun i : Fin n => k.testBit i) = k := by
    rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt (hk'.trans_le hN)]
  exact mem_image.mpr ⟨fun i => k.testBit i, mem_filter.mpr ⟨mem_univ _, by rwa [h1]⟩, h1⟩

/-- The probability of an event for uniform bits. -/
theorem prob_uniform (n : ℕ) (E : (Fin n → Bool) → Prop) [DecidablePred E] :
    prob (PMF.uniformOfFintype (Fin n → Bool)) {u | E u} = #(univ.filter E) / 2 ^ n := by
  classical
  rw [prob, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  congr 1
  · rw [Fintype.card_subtype]
    rfl
  · push_cast
    rfl

/-- Two laws of one bit. -/
theorem tv_bool_le (p q : PMF Bool) : tv p q ≤ |(p true).toReal - (q true).toReal| := by
  have h (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
    have h1 := TV.tsum_toReal p
    rw [tsum_bool] at h1
    linarith
  refine (tv_le_half_sum p q).trans (le_of_eq ?_)
  rw [Fintype.sum_bool, h p, h q, sub_sub_sub_cancel_left, abs_sub_comm (q true).toReal]
  ring

theorem coin_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p true).toReal = p := by
  have h : min p.toNNReal 1 = p.toNNReal := min_eq_left (Real.toNNReal_le_one.mpr h1)
  rw [coin, PMF.bernoulli_apply, h]
  exact Real.coe_toNNReal p h0

/-- **A coin from uniform bits.** The result is `true` if the number with the digits `u` is below `N u`. If
all numbers `N u / 2^n` are within `δ` of `p`, then the law is within `δ + 1 / 2^n` of a coin with the bias
`p`. -/
theorem tv_coin_le {n : ℕ} {N : (Fin n → Bool) → ℕ} {p δ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hN : ∀ u, |p - N u / 2 ^ n| ≤ δ) :
    tv ((PMF.uniformOfFintype (Fin n → Bool)).map fun u => decide (Nat.ofBits u < N u)) (coin p) ≤
      δ + 1 / 2 ^ n := by
  classical
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hN fun _ => false)
  refine (tv_bool_le _ _).trans ?_
  have h3 : (((PMF.uniformOfFintype (Fin n → Bool)).map fun u => decide (Nat.ofBits u < N u)) true).toReal =
      #(univ.filter fun u : Fin n → Bool => Nat.ofBits u < N u) / 2 ^ n := by
    rw [← PMF.toOuterMeasure_apply_singleton, ← prob_uniform, ← prob, prob_map]
    congr 1
    ext u
    simp
  rw [h3, coin_true h0 h1]
  set M := #(univ.filter fun u : Fin n → Bool => Nat.ofBits u < N u) with hM
  have hup : (M : ℝ) ≤ 2 ^ n * (p + δ) + 1 := by
    have h4 : M ≤ ⌈2 ^ n * (p + δ)⌉₊ := by
      refine le_trans (card_le_card fun u hu => ?_) (card_ofBits_lt_le n _)
      refine mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2.trans_le ?_⟩
      have h5 := (abs_le.mp (hN u)).1
      have h6 : (N u : ℝ) ≤ 2 ^ n * (p + δ) := by
        rw [← div_le_iff₀' h2n]
        linarith
      exact_mod_cast h6.trans (Nat.le_ceil _)
    have h5 := Nat.ceil_lt_add_one (show 0 ≤ 2 ^ n * (p + δ) by positivity)
    have h6 : (M : ℝ) ≤ ⌈2 ^ n * (p + δ)⌉₊ := by exact_mod_cast h4
    linarith
  have hlow : 2 ^ n * (p - δ) - 1 ≤ M := by
    have h4 : ⌊2 ^ n * (p - δ)⌋₊ ≤ M := by
      have h5 : ⌊2 ^ n * (p - δ)⌋₊ ≤ 2 ^ n := by
        refine Nat.floor_le_of_le ?_
        push_cast
        have : p - δ ≤ 1 := by linarith
        nlinarith
      rw [← card_ofBits_lt h5]
      refine card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2.trans_le ?_⟩
      refine Nat.floor_le_of_le ?_
      have h6 := (abs_le.mp (hN u)).2
      rw [← le_div_iff₀' h2n]
      linarith
    have h5 := Nat.lt_floor_add_one (2 ^ n * (p - δ))
    have h6 : (⌊2 ^ n * (p - δ)⌋₊ : ℝ) ≤ M := by exact_mod_cast h4
    linarith
  have e : (M : ℝ) / 2 ^ n - p = (M - 2 ^ n * p) / 2 ^ n := by field_simp
  have e' : δ + 1 / 2 ^ n = (2 ^ n * δ + 1) / 2 ^ n := by field_simp
  rw [e, e', abs_div, abs_of_pos h2n]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) h2n.le
  · linarith
  · linarith

end TableCircuits

/-- **One coin with a computed bias.** Let `q x` be a natural number, and let `u x` be `n` bits of the input.
There is a bit `B x`, with `6 n + 7` more gates, such that for uniform `u` the law of `B` is within `δ + 1 /
2 ^ n` of a coin with the bias `p`, if all `q x / 2 ^ n` are within `δ` of `p`. Here `x ω` is the input with
the random bits `ω`. -/
theorem NatSize.exists_coin {q : X → ℕ} (hq : NatSize S s q) (hqn : ∀ x, q x ≤ 2 ^ n)
    {u : X → Fin n → Bool} (hu : ∀ i, (fun x => u x i) ∈ S.wire) :
    ∃ B : X → Bool, BitSize S (s + 6 * n + 7) B ∧
      ∀ (x : (Fin n → Bool) → X) {p δ : ℝ}, 0 ≤ p → p ≤ 1 → (∀ ω, u (x ω) = ω) →
        (∀ ω, |(q (x ω) : ℝ) / 2 ^ n - p| ≤ δ) →
          tv ((PMF.uniformOfFintype (Fin n → Bool)).map fun ω => B (x ω)) (coin p) ≤ δ + 1 / 2 ^ n := by
  have hu' : NatSize S 0 fun x => Nat.ofBits (u x) := HasSize.of_mem fun i => by
    by_cases hi : i < n
    · have e : (fun x => (Nat.ofBits (u x)).testBit i) = fun x => u x ⟨i, hi⟩ :=
        funext fun x => Nat.testBit_ofBits_lt (u x) i hi
      rw [e]
      exact hu ⟨i, hi⟩
    · have e : (fun x => (Nat.ofBits (u x)).testBit i) = fun _ => false :=
        funext fun x => Nat.testBit_ofBits_ge (u x) i (not_lt.mp hi)
      rw [e]
      exact S.const_mem_wire false
  have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hB := NatSize.lt (w := n + 1) hu' hq (fun x => (Nat.ofBits_lt_two_pow (u x)).trans hlt)
    fun x => (hqn x).trans_lt hlt
  refine ⟨_, hB.mono (by omega), fun x p δ h0 h1 hx hp => ?_⟩
  have h3 := tv_coin_le (N := fun ω => q (x ω)) h0 h1 fun ω => by
    rw [abs_sub_comm]
    exact hp ω
  simpa only [hx] using h3

section Coin
variable {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A P : ℝ} {m N : ℕ} {f g h : 𝒳.Cfg → ℂ} {a b D l ϱ p : ℕ}

/-- **A coin whose bias is a quotient of two local computations**, for `Re h ≥ 2 ^ (-k)`. It uses `n =
localDigits D l k p` uniform bits `u x`. If the quotient is within `ε` of a number `r` in the unit interval,
then the law of the coin is within `ε + 2 / 2 ^ p` of the coin with the bias `r`. Here `x ω` is an input with
the random bits `ω`, and the input bits `y` of the local computation do not depend on `ω`. -/
theorem LocalSum.exists_coin {k : ℕ} (hg : LocalSum 𝒳 ρ A P m N g) (hh : LocalSum 𝒳 ρ A P m N h)
    (hs : LocalSizes 𝒳 ρ A P m N a b D l ϱ (p + 2 * k + 3)) {ι : X → 𝒳.Cfg}
    (hI : ∀ i, (fun x => (ι x).1 i) ∈ S.wire) (hJ : ∀ j, (fun x => (ι x).2 j) ∈ S.wire)
    (hh0 : ∀ x, 1 / 2 ^ k ≤ (h (ι x)).re) (hgh : ∀ x, |(g (ι x)).re| ≤ 2 ^ k * (h (ι x)).re)
    {u : X → Fin (localDigits D l k p) → Bool} (hu : ∀ i, (fun x => u x i) ∈ S.wire) :
    ∃ B : X → Bool, BitSize S (localCost m N a b D l k p + 6 * localDigits D l k p + 7) B ∧
      ∀ (x : (Fin (localDigits D l k p) → Bool) → X) (y : 𝒳.Cfg), (∀ ω, u (x ω) = ω) → (∀ ω, ι (x ω) = y) →
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → tv ((PMF.uniformOfFintype _).map fun ω => B (x ω)) (coin r) ≤
          |(g y).re / (h y).re - r| + 2 / 2 ^ p := by
  obtain ⟨q, h1, h2, h3⟩ := hg.exists_probability hh hs hI hJ hh0 hgh
  obtain ⟨B, hB, hB'⟩ := h1.exists_coin h2 hu
  refine ⟨B, hB, fun x y hx hy r hr0 hr1 => ?_⟩
  have h4 := hB' x (δ := |(g y).re / (h y).re - r| + 1 / 2 ^ p) hr0 hr1 hx fun ω => by
    have := h3 (x ω) r hr0 hr1
    rwa [hy ω] at this
  refine h4.trans ?_
  have h7 : (1 : ℝ) / 2 ^ localDigits D l k p ≤ 1 / 2 ^ p :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by rw [localDigits]; omega))
  calc _ ≤ |(g y).re / (h y).re - r| + 1 / 2 ^ p + 1 / 2 ^ p := by linarith
    _ = |(g y).re / (h y).re - r| + 2 / 2 ^ p := by ring

end Coin

end LocalExpectations
