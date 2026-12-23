import GibbsDepth.RegisterChannels

/-!
# Section 14.5: why one step of the sweep halves the information

A reference `X` and an interval `I` of registers are given, with a conditioner `Z`. Some registers `Dm` of `I`
are measured, but only with probability one half, and the outcome is recorded together with the coin.

* `coin M` is the randomized version of the measurement `M`, with outcomes `Option κ`.
* `sweep_step` is Lemma 21: if `I(X : I' | Z P_L P_R) ≤ e` and `I(X : P_R | Z P_L b) ≤ e'` for the record `b`
  of the full measurement, then `I(X : I' | Z P_L b*) ≤ ½ (I(X : I | Z) + e + e')` for the record `b*` of the
  randomized one. `sweep_step'` is the weaker form without the factor one half on the errors.
* `halving` is the iteration, Eq. (357): `q_n ≤ 2⁻ⁿ q_0 + max (e_j + e'_j)`.

## Register form

* `Measurement R` is a measurement together with the register of its record. `runAll l` performs a list of
  them. Measurements on disjoint registers commute (`runAll_perm`), and they do not change the reductions,
  entropies and conditional informations of other registers (`marg_runAll`, `H_runAll`, `cmi_runAll`).
* `cmi_runAll_le_of_subset`: a bound `I(X₀ : C | B) ≤ e` for the original state holds after measurements of
  registers in `X₀`. The records join `X₀`, and any part of `X₀` and of the records may be moved into the
  conditioner.
* `cmi_le_cmi_add_sum_log_card` undoes an extra conditioning at the cost of twice the log dimension per
  register, as in the first group of steps of Section 14.6.
* `sweep_advance` is one step with its geometry. The physical registers `L₁`, `P_L`, `L₂` leave the interval
  on the left and join the conditioner, with the record. `ArcStep R` has the data of one step, and
  `ArcStep.cmi_tossed_le` is the same statement for these data.
* `SweepGeometry.cmi_sweepState_le` is Eq. (357) for `n` steps with hypotheses on the current states, and
  `SweepGeometry.cmi_sweepState_le_of_original` has hypotheses on the original state only.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace SweepStep
open Reg

theorem star_inv_sqrt_two_mul : star ((√2)⁻¹ : ℂ) * ((√2)⁻¹ : ℂ) = 1 / 2 := by
  have h : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h]
  norm_num

theorem conj_coin {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {D : Finset ι} (N : Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    place D (((√2)⁻¹ : ℂ) • N) * ρ * (place D (((√2)⁻¹ : ℂ) • N))ᴴ =
      (1 / 2 : ℂ) • (place D N * ρ * (place D N)ᴴ) := by
  rw [map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm, star_inv_sqrt_two_mul]

/-- The conditional mutual information only depends on the reduction to the three regions. -/
theorem cmi_eq_of_marg {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A B C : Finset ι} {ρ σ : Matrix (Joint R) (Joint R) ℂ}
    (h : marg (A ∪ B ∪ C) ρ = marg (A ∪ B ∪ C) σ) : cmi ρ A C B = cmi σ A C B := by
  rw [cmi, cmi, H_eq_of_subset (subset_refl _) h, H_eq_of_subset subset_union_left h,
    H_eq_of_subset (subset_union_right.trans subset_union_left) h,
    H_eq_of_subset (union_subset_union_left subset_union_right) h]

end SweepStep

namespace Reg
open Registers SweepStep

/-! ### The randomized measurement -/

section Coin
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- The randomized measurement of Lemma 21: toss a fair coin to perform or skip the measurement `M`. The
outcome `none` records that it was skipped. -/
def coin (M : κ → Matrix n n ℂ) : Option κ → Matrix n n ℂ
  | none => ((√2)⁻¹ : ℂ) • 1
  | some a => ((√2)⁻¹ : ℂ) • M a

omit [Fintype n] [Fintype κ] in
@[simp] theorem coin_none (M : κ → Matrix n n ℂ) : coin M none = ((√2)⁻¹ : ℂ) • 1 := rfl

omit [Fintype n] [Fintype κ] in
@[simp] theorem coin_some (M : κ → Matrix n n ℂ) (a : κ) : coin M (some a) = ((√2)⁻¹ : ℂ) • M a := rfl

/-- The randomized measurement is a measurement. -/
theorem sum_coin {M : κ → Matrix n n ℂ} (hM : ∑ a, (M a)ᴴ * M a = 1) :
    ∑ b, (coin M b)ᴴ * coin M b = 1 := by
  rw [Fintype.sum_option]
  simp only [coin_none, coin_some, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← smul_sum, hM, star_inv_sqrt_two_mul, conjTranspose_one, Matrix.one_mul, mul_comm _ (star _)]
  rw [← add_smul]
  norm_num

end Coin

section CoinRecord
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D : Finset ι} {i : ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
  {κ : Type*} [Fintype κ] {M : κ → Matrix (Part R D) (Part R D) ℂ}

omit [Fintype κ] in
theorem outcomeProb_coin_some (a : κ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    outcomeProb D (coin M) (some a) ρ = outcomeProb D M a ρ / 2 := by
  rw [outcomeProb, coin_some, conj_coin, trace_smul, outcomeProb, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  ring

omit [Fintype κ] in
theorem outcomeProb_coin_none (hρ : IsDensity ρ) : outcomeProb D (coin M) none ρ = 1 / 2 := by
  rw [outcomeProb, coin_none, conj_coin, map_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    trace_smul, hρ.tr, smul_eq_mul, mul_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.ofReal_re]

omit [Fintype κ] in
theorem outcomeState_coin_some (a : κ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    outcomeState D (coin M) (some a) ρ = outcomeState D M a ρ := by
  rw [outcomeState, outcomeProb_coin_some, coin_some, conj_coin, outcomeState, smul_smul]
  congr 1
  push_cast
  by_cases h : (outcomeProb D M a ρ : ℂ) = 0
  · rw [h]; simp
  · field_simp

omit [Fintype κ] in
theorem outcomeState_coin_none (hρ : IsDensity ρ) : outcomeState D (coin M) none ρ = ρ := by
  rw [outcomeState, outcomeProb_coin_none hρ, coin_none, conj_coin, map_one, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  norm_num

/-- Given the coin and the outcome, the information is the mean of the one before the measurement and of
the one after it. -/
theorem cmi_record_coin (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) {r : Option κ → R i}
    (hr : r.Injective) {r' : κ → R i} (hr' : r'.Injective) (hi : i ∉ A ∪ B ∪ C) :
    cmi (record i r D (coin M) ρ) A C (insert i B) =
      (cmi ρ A C B + cmi (record i r' D M ρ) A C (insert i B)) / 2 := by
  rw [cmi_record_eq_sum hρ (sum_coin hM) hr hi, cmi_record_eq_sum hρ hM hr' hi, Fintype.sum_option,
    outcomeProb_coin_none hρ, outcomeState_coin_none hρ]
  simp only [outcomeProb_coin_some, outcomeState_coin_some]
  rw [add_div, sum_div]
  congr 1
  · ring
  · exact sum_congr rfl fun a _ => by ring

/-- The average information given the record does not depend on the letters that are used, or on the
register in which it is written. -/
theorem cmi_record_congr (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) {j : ι} {r : κ → R i}
    (hr : r.Injective) {r' : κ → R j} (hr' : r'.Injective) (hi : i ∉ A ∪ B ∪ C) (hj : j ∉ A ∪ B ∪ C) :
    cmi (record i r D M ρ) A C (insert i B) = cmi (record j r' D M ρ) A C (insert j B) := by
  rw [cmi_record_eq_sum hρ hM hr hi, cmi_record_eq_sum hρ hM hr' hj]

end CoinRecord

/-! ### One step -/

section Sweep
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {X Z L₁ PL L₂ PR I I' Dm : Finset ι} {i : ι}
  {ρ : Matrix (Joint R) (Joint R) ℂ} {κ : Type*} [Fintype κ]
  {M : κ → Matrix (Part R Dm) (Part R Dm) ℂ}

/-- **Lemma 21, Eq. (353).** The registers `Dm` are measured with probability one half, and the coin and the
outcome are recorded in the register `i`. The second hypothesis is about the record of the measurement
without the coin. The set `PR` need not be a part of the interval `I`. -/
theorem sweep_step (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) {r : Option κ → R i}
    (hr : r.Injective) {r' : κ → R i} (hr' : r'.Injective) (hI : PL ∪ I' ∪ Dm ⊆ I) (hXI : Disjoint X I)
    (hXR : Disjoint X PR) (hZ : Disjoint Dm Z) (hL : Disjoint Dm PL) (hR : Disjoint Dm PR)
    (hi : i ∉ X ∪ Z ∪ PL ∪ PR ∪ I' ∪ Dm) {e e' : ℝ} (h1 : cmi ρ X I' (Z ∪ PL ∪ PR) ≤ e)
    (h2 : cmi (record i r' Dm M ρ) X PR (insert i (Z ∪ PL)) ≤ e') :
    cmi (record i r Dm (coin M) ρ) X I' (insert i (Z ∪ PL)) ≤ (cmi ρ X I Z + e + e') / 2 := by
  simp only [mem_union, not_or] at hi
  obtain ⟨⟨⟨⟨⟨iX, iZ⟩, iL⟩, iR⟩, iI⟩, iD⟩ := hi
  set ρ' := record i r' Dm M ρ with hρ'
  have hρ'd : IsDensity ρ' := isDensity_record hρ r' hM
  have hXi : Disjoint X {i} := disjoint_singleton_right.mpr iX
  have hXI' : Disjoint X I' :=
    hXI.mono_right ((subset_union_right.trans subset_union_left : I' ⊆ PL ∪ I' ∪ Dm).trans hI)
  have hXD : Disjoint X Dm := hXI.mono_right (subset_union_right.trans hI)
  have hDB : Disjoint Dm (Z ∪ PL) := disjoint_union_right.mpr ⟨hZ, hL⟩
  -- the measurement is performed
  have s1 := cmi_record_add_le (A := I' ∪ Dm) (B := Z ∪ PL) (C := X) hρ hM r' subset_union_right hXD.symm
    hDB (by simp [iX, iZ, iL, iI, iD])
  have s2 : cmi ρ (I' ∪ Dm) X (Z ∪ PL) ≤ cmi ρ X I Z := by
    have h3 := cmi_chain_left ρ PL (I' ∪ Dm) X Z
    have h4 : 0 ≤ cmi ρ PL X Z :=
      cmi_nonneg hρ (hXI.mono_right ((subset_union_left.trans subset_union_left).trans hI)).symm Z
    have h5 : cmi ρ (PL ∪ (I' ∪ Dm)) X Z ≤ cmi ρ I X Z :=
      cmi_mono_left hρ hXI.symm (by rwa [← union_assoc]) Z
    rw [cmi_comm ρ X I]
    linarith
  have s3 : cmi ρ' X I' (insert i (Z ∪ PL)) ≤ cmi ρ' (I' ∪ Dm) X (insert i (Z ∪ PL)) := by
    rw [cmi_comm ρ' X]
    exact cmi_mono_left hρ'd (disjoint_union_left.mpr ⟨hXI'.symm, hXD.symm⟩) subset_union_left _
  -- the measurement is skipped
  have s4 : cmi ρ X I' (Z ∪ PL) ≤ cmi ρ X PR (Z ∪ PL) + e := by
    have h3 := cmi_chain ρ X PR I' (Z ∪ PL)
    have h4 : cmi ρ X I' (Z ∪ PL) ≤ cmi ρ X (PR ∪ I') (Z ∪ PL) :=
      cmi_mono_right hρ (disjoint_union_right.mpr ⟨hXR, hXI'⟩) subset_union_right _
    linarith
  have s5 : cmi ρ' X PR (Z ∪ PL) = cmi ρ X PR (Z ∪ PL) :=
    cmi_eq_of_marg (marg_record_of_disjoint (by simp [iX, iZ, iL, iR])
      (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hXD, hDB.symm⟩, hR.symm⟩) r' hM ρ)
  have s6 : cmi ρ' X PR (Z ∪ PL) ≤ cmi ρ' {i} X (Z ∪ PL) + e' := by
    have h3 := cmi_chain ρ' X {i} PR (Z ∪ PL)
    have h4 : cmi ρ' X PR (Z ∪ PL) ≤ cmi ρ' X ({i} ∪ PR) (Z ∪ PL) :=
      cmi_mono_right hρ'd (disjoint_union_right.mpr ⟨hXi, hXR⟩) subset_union_right _
    rw [union_comm (Z ∪ PL) {i}, ← insert_eq i (Z ∪ PL)] at h3
    rw [cmi_comm ρ' {i}]
    linarith
  rw [cmi_record_coin hρ hM hr hr' (by simp [iX, iZ, iL, iI])]
  linarith

/-- A weaker form of Lemma 21, in which the errors are not halved, for an interval `I` that contains all four
sets. -/
theorem sweep_step' (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) {r : Option κ → R i}
    (hr : r.Injective) {r' : κ → R i} (hr' : r'.Injective) (hI : PL ∪ PR ∪ I' ∪ Dm ⊆ I)
    (hXI : Disjoint X I) (hZ : Disjoint Dm Z) (hL : Disjoint Dm PL) (hR : Disjoint Dm PR)
    (hi : i ∉ X ∪ Z ∪ I) {e e' : ℝ} (h1 : cmi ρ X I' (Z ∪ PL ∪ PR) ≤ e)
    (h2 : cmi (record i r' Dm M ρ) X PR (Z ∪ PL ∪ {i}) ≤ e') :
    cmi (record i r Dm (coin M) ρ) X I' (Z ∪ PL ∪ {i}) ≤ 1 / 2 * cmi ρ X I Z + e + e' := by
  have hL' : PL ⊆ I := (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hI
  have hR' : PR ⊆ I := (subset_union_right.trans (subset_union_left.trans subset_union_left)).trans hI
  have hI' : I' ⊆ I := (subset_union_right.trans subset_union_left).trans hI
  have hD' : Dm ⊆ I := subset_union_right.trans hI
  simp only [mem_union, not_or] at hi
  have hXR := hXI.mono_right hR'
  rw [union_comm _ {i}, ← insert_eq] at h2 ⊢
  have h3 := sweep_step hρ hM hr hr' (union_subset (union_subset hL' hI') hD') hXI hXR hZ hL hR
    (by simp only [mem_union, not_or]
        exact ⟨⟨⟨⟨⟨hi.1.1, hi.1.2⟩, fun h => hi.2 (hL' h)⟩, fun h => hi.2 (hR' h)⟩, fun h => hi.2 (hI' h)⟩,
          fun h => hi.2 (hD' h)⟩) h1 h2
  have h4 : 0 ≤ e := (cmi_nonneg hρ (hXI.mono_right hI') _).trans h1
  have h5 : 0 ≤ e' := (cmi_nonneg (isDensity_record hρ r' hM) hXR _).trans h2
  linarith

/-- Undoing an extra conditioning, Section 14.6. The registers `E₁` are taken out of the conditioner and the
registers `E₂` are restored, at the cost of twice the log dimension of each of them. -/
theorem cmi_le_cmi_add_sum_log_card (hρ : IsDensity ρ) {C C₀ B E₁ E₂ : Finset ι}
    (hd : Disjoint X (E₁ ∪ C₀ ∪ E₂)) (hC : C ⊆ E₁ ∪ C₀ ∪ E₂) :
    cmi ρ X C B ≤ cmi ρ X C₀ (B ∪ E₁) +
      2 * (∑ j ∈ E₁, Real.log (Fintype.card (R j)) + ∑ j ∈ E₂, Real.log (Fintype.card (R j))) := by
  have h1 := cmi_mono_right hρ hd hC B
  rw [cmi_chain, cmi_chain] at h1
  have h2 := cmi_le hρ E₁ X B
  have h3 := cmi_le hρ E₂ X (B ∪ (E₁ ∪ C₀))
  rw [cmi_comm] at h2 h3
  linarith

/-- One step of the sweep with its geometry. The current conditioner is `Z` and the current paired interval
is `I`. On the left the physical registers `L₁`, `PL`, `L₂` leave the interval, in this order from the
outside. First `L₁` is moved into the conditioner, then Lemma 21 is applied with the interval `L₂ ∪ I'`, and
then `L₂` joins `PL` in the conditioner. All other registers of `I` that are not in the next interval `I'`
are discarded. -/
theorem sweep_advance (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) {r : Option κ → R i}
    (hr : r.Injective) {r' : κ → R i} (hr' : r'.Injective) (hI : L₁ ∪ PL ∪ L₂ ∪ I' ∪ Dm ⊆ I)
    (hXI : Disjoint X I) (hXR : Disjoint X PR) (hZ : Disjoint Dm Z) (hL : Disjoint Dm (L₁ ∪ PL ∪ L₂))
    (hR : Disjoint Dm PR) (hi : i ∉ X ∪ Z ∪ I ∪ PR) {e e' : ℝ}
    (h1 : cmi ρ X (L₂ ∪ I') (Z ∪ L₁ ∪ PL ∪ PR) ≤ e)
    (h2 : cmi (record i r' Dm M ρ) X PR (insert i (Z ∪ L₁ ∪ PL)) ≤ e') :
    cmi (record i r Dm (coin M) ρ) X I' (insert i (Z ∪ (L₁ ∪ PL ∪ L₂))) ≤
      (cmi ρ X I Z + e + e') / 2 := by
  have k1 : L₁ ⊆ I := fun x hx => hI (by simp [hx])
  have k2 : PL ⊆ I := fun x hx => hI (by simp [hx])
  have k3 : L₂ ⊆ I := fun x hx => hI (by simp [hx])
  have k4 : I' ⊆ I := fun x hx => hI (by simp [hx])
  have k5 : Dm ⊆ I := fun x hx => hI (by simp [hx])
  simp only [mem_union, not_or] at hi
  obtain ⟨⟨⟨iX, iZ⟩, iI⟩, iR⟩ := hi
  have hd1 : Disjoint Dm L₁ := hL.mono_right (subset_union_left.trans subset_union_left)
  have hd2 : Disjoint Dm PL := hL.mono_right (subset_union_right.trans subset_union_left)
  have h3 := sweep_step (Z := Z ∪ L₁) (I' := L₂ ∪ I') (I := PL ∪ (L₂ ∪ I') ∪ Dm) hρ hM hr hr'
    (subset_refl _) (hXI.mono_right (union_subset (union_subset k2 (union_subset k3 k4)) k5)) hXR
    (disjoint_union_right.mpr ⟨hZ, hd1⟩) hd2 hR
    (by simp only [mem_union, not_or]
        exact ⟨⟨⟨⟨⟨iX, iZ, fun h => iI (k1 h)⟩, fun h => iI (k2 h)⟩, iR⟩, fun h => iI (k3 h),
          fun h => iI (k4 h)⟩, fun h => iI (k5 h)⟩) h1 h2
  have h4 : cmi ρ X (PL ∪ (L₂ ∪ I') ∪ Dm) (Z ∪ L₁) ≤ cmi ρ X I Z :=
    (cmi_union_cond_le hρ (hXI.mono_right k1) _ _).trans
      (cmi_mono_right hρ hXI (union_subset k1 (union_subset (union_subset k2 (union_subset k3 k4)) k5)) Z)
  have h5 : cmi (record i r Dm (coin M) ρ) X I' (insert i (Z ∪ (L₁ ∪ PL ∪ L₂))) ≤
      cmi (record i r Dm (coin M) ρ) X (L₂ ∪ I') (insert i (Z ∪ L₁ ∪ PL)) := by
    have h6 := cmi_union_cond_le (isDensity_record hρ r (sum_coin hM)) (hXI.mono_right k3) I'
      (insert i (Z ∪ L₁ ∪ PL))
    have e1 : insert i (Z ∪ L₁ ∪ PL) ∪ L₂ = insert i (Z ∪ (L₁ ∪ PL ∪ L₂)) := by
      simp only [insert_union, union_assoc]
    rwa [e1] at h6
  linarith

end Sweep

/-! ### Iteration -/

/-- The iteration of Eq. (353) for real numbers, with the constant of Eq. (357). -/
theorem halving {q ε : ℕ → ℝ} {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (hε : ∀ k < n, ε k ≤ m)
    (h : ∀ k < n, q (k + 1) ≤ (q k + ε k) / 2) : q n ≤ q 0 / 2 ^ n + m := by
  have key : ∀ k ≤ n, q k ≤ q 0 / 2 ^ k + (1 - 1 / 2 ^ k) * m := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := h k hk
      have h3 := hε k hk
      have e1 : q 0 / 2 ^ (k + 1) = q 0 / 2 ^ k / 2 := by rw [pow_succ, div_div]
      have e2 : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ, div_div]
      rw [e1, e2]
      linarith
  refine (key n le_rfl).trans ?_
  have h1 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  nlinarith

/-- The iteration of the weaker recursion `q (k + 1) ≤ q k / 2 + ε k`, as in `sweep_step'`. -/
theorem halving_two_mul {q ε : ℕ → ℝ} {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (hε : ∀ k < n, ε k ≤ m)
    (h : ∀ k < n, q (k + 1) ≤ q k / 2 + ε k) : q n ≤ q 0 / 2 ^ n + 2 * m :=
  halving (ε := fun k => 2 * ε k) (by linarith) (fun k hk => by linarith [hε k hk]) fun k hk => by
    linarith [h k hk]

/-! ### Lists of recorded measurements -/

/-- A measurement of the registers in `dom` together with the register `site` in which its outcome is
written, and the letters that are used. -/
structure Measurement {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] where
  /-- The outcomes. -/
  Out : Type
  [fin : Fintype Out]
  /-- The measured registers. -/
  dom : Finset ι
  /-- The Kraus matrices. -/
  kraus : Out → Matrix (Part R dom) (Part R dom) ℂ
  sum_kraus : ∑ a, (kraus a)ᴴ * kraus a = 1
  /-- The register of the record. -/
  site : ι
  /-- The letter that is written for each outcome. -/
  letter : Out → R site

attribute [instance] Measurement.fin

section Lists
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B B' C X X₀ : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- A recorded measurement of other registers does not change the conditional mutual information. -/
theorem cmi_record_of_disjoint {κ : Type*} [Fintype κ] {D : Finset ι} {i : ι} (hi : i ∉ A ∪ B ∪ C)
    (hD : Disjoint (A ∪ B ∪ C) D) (r : κ → R i) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    cmi (record i r D M ρ) A C B = cmi ρ A C B :=
  cmi_eq_of_marg (marg_record_of_disjoint hi hD r hM ρ)

/-- Fresh registers do not change the conditional mutual information of the others. -/
theorem cmi_extend_map {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (φ : ι' ↪ ι) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) (A C B : Finset ι') :
    cmi (extend φ w₀ τ) (A.map φ) (C.map φ) (B.map φ) = cmi τ A C B := by
  simp only [cmi, ← map_union, H_extend_map]

/-- Channels on disjoint registers commute. -/
theorem chan_comm {κ κ' : Type*} [Fintype κ] [Fintype κ'] {D D' : Finset ι} (h : Disjoint D D')
    (K : κ → Matrix (Part R D) (Part R D) ℂ) (K' : κ' → Matrix (Part R D') (Part R D') ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : chan D K (chan D' K' ρ) = chan D' K' (chan D K ρ) := by
  simp only [chan_apply, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have h1 := (place_commute h (K a) (K' b)).eq
  have h2 := (place_commute h (K a)ᴴ (K' b)ᴴ).eq
  rw [place_conjTranspose, place_conjTranspose] at h2
  calc _ = place D (K a) * place D' (K' b) * ρ * ((place D' (K' b))ᴴ * (place D (K a))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, ← h2]; simp only [Matrix.mul_assoc]

namespace Measurement

/-- The registers that a measurement acts on: the measured ones and the record. -/
def supp (m : Measurement R) : Finset ι := insert m.site m.dom

/-- Perform the measurement and write the record. -/
def run (m : Measurement R) : Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ :=
  record m.site m.letter m.dom m.kraus

theorem isDensity_run (m : Measurement R) (hρ : IsDensity ρ) : IsDensity (m.run ρ) :=
  isDensity_record hρ _ m.sum_kraus

/-- Registers that are neither measured nor used for the record keep their joint state. -/
theorem marg_run (m : Measurement R) (h : Disjoint A m.supp) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (m.run ρ) = marg A ρ := by
  rw [supp, disjoint_insert_right] at h
  exact marg_record_of_disjoint h.1 h.2 _ m.sum_kraus ρ

/-- Data processing for a recorded measurement at one end. The record joins this end. -/
theorem cmi_run_le (m : Measurement R) (hρ : IsDensity ρ) (hA : m.dom ⊆ A) (hB : Disjoint m.supp B)
    (hC : Disjoint m.supp C) : cmi (m.run ρ) (insert m.site A) C B ≤ cmi ρ A C B := by
  rw [supp, disjoint_insert_left] at hB hC
  by_cases hi : m.site ∈ A
  · haveI := hρ.nonempty
    rw [insert_eq_of_mem hi, run, record_eq_chan]
    exact cmi_chan_le hρ (sum_recordKraus _ m.sum_kraus) (insert_subset hi hA)
      (disjoint_insert_left.mpr hC) (disjoint_insert_left.mpr hB)
  · exact cmi_record_le hρ m.sum_kraus _ hA hC.2 hB.2 (by simp [hi, hB.1, hC.1])

/-- Measurements on disjoint registers commute. -/
theorem run_comm (m m' : Measurement R) (h : Disjoint m.supp m'.supp)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : m.run (m'.run ρ) = m'.run (m.run ρ) := by
  rw [run, run, record_eq_chan, record_eq_chan, record_eq_chan, record_eq_chan]
  exact chan_comm h _ _ ρ

end Measurement

/-- Perform the measurements of a list, the first one first. -/
def runAll (l : List (Measurement R)) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Joint R) (Joint R) ℂ := l.foldl (fun ρ m => m.run ρ) ρ

@[simp] theorem runAll_nil (ρ : Matrix (Joint R) (Joint R) ℂ) : runAll [] ρ = ρ := rfl

@[simp] theorem runAll_cons (m : Measurement R) (l : List (Measurement R))
    (ρ : Matrix (Joint R) (Joint R) ℂ) : runAll (m :: l) ρ = runAll l (m.run ρ) := rfl

theorem runAll_append (l l' : List (Measurement R)) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    runAll (l ++ l') ρ = runAll l' (runAll l ρ) := List.foldl_append

theorem runAll_concat (l : List (Measurement R)) (m : Measurement R)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : runAll (l ++ [m]) ρ = m.run (runAll l ρ) := runAll_append _ _ _

theorem isDensity_runAll (l : List (Measurement R)) (hρ : IsDensity ρ) : IsDensity (runAll l ρ) := by
  induction l generalizing ρ with
  | nil => exact hρ
  | cons m l ih => exact ih (m.isDensity_run hρ)

/-- Registers that are neither measured nor used for records keep their joint state. -/
theorem marg_runAll {l : List (Measurement R)} (h : ∀ m ∈ l, Disjoint A m.supp)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg A (runAll l ρ) = marg A ρ := by
  induction l generalizing ρ with
  | nil => rfl
  | cons m l ih =>
    rw [runAll_cons, ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')),
      m.marg_run (h m List.mem_cons_self)]

/-- Measurements of other registers, with fresh registers for the records, do not change entropies. -/
theorem H_runAll {l : List (Measurement R)} (h : ∀ m ∈ l, Disjoint A m.supp)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : H (runAll l ρ) A = H ρ A := by
  rw [H, H, marg_runAll h]

/-- Measurements of other registers, with fresh registers for the records, do not change the conditional
mutual information. -/
theorem cmi_runAll {l : List (Measurement R)} (h : ∀ m ∈ l, Disjoint (A ∪ B ∪ C) m.supp)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : cmi (runAll l ρ) A C B = cmi ρ A C B :=
  cmi_eq_of_marg (marg_runAll h ρ)

/-- The registers that hold the records of a list of measurements. -/
def sites (l : List (Measurement R)) : Finset ι := (l.map Measurement.site).toFinset

omit [Fintype ι] in
@[simp] theorem mem_sites {l : List (Measurement R)} {i : ι} : i ∈ sites l ↔ ∃ m ∈ l, m.site = i := by
  simp [sites]

/-- Data processing for a list of recorded measurements at one end. The records join this end. -/
theorem cmi_runAll_le {l : List (Measurement R)} (hρ : IsDensity ρ) (hA : ∀ m ∈ l, m.dom ⊆ A)
    (hB : ∀ m ∈ l, Disjoint m.supp B) (hC : ∀ m ∈ l, Disjoint m.supp C) :
    cmi (runAll l ρ) (A ∪ sites l) C B ≤ cmi ρ A C B := by
  induction l generalizing ρ A with
  | nil => simp [sites]
  | cons m l ih =>
    have h1 := ih (A := insert m.site A) (m.isDensity_run hρ)
      (fun m' hm' => (hA m' (List.mem_cons_of_mem _ hm')).trans (subset_insert _ _))
      (fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')) fun m' hm' => hC m' (List.mem_cons_of_mem _ hm')
    have h2 := m.cmi_run_le hρ (hA m List.mem_cons_self) (hB m List.mem_cons_self)
      (hC m List.mem_cons_self)
    have e : A ∪ sites (m :: l) = insert m.site A ∪ sites l := by
      rw [sites, List.map_cons, List.toFinset_cons, union_insert, insert_union]
      rfl
    rw [runAll_cons, e]
    exact h1.trans h2

/-- **Hypotheses on the original state carry over.** A bound for `I(X₀ : C | B)` in the state `ρ` holds also
after measurements of registers in `X₀`. Any part of `X₀` and of the records may be moved into the
conditioner, and any part may be discarded. -/
theorem cmi_runAll_le_of_subset {l : List (Measurement R)} (hρ : IsDensity ρ)
    (hl : ∀ m ∈ l, m.dom ⊆ X₀) (hlB : ∀ m ∈ l, m.site ∉ B) (hlC : ∀ m ∈ l, m.site ∉ C)
    (hXB : Disjoint X₀ B) (hXC : Disjoint X₀ C) (hX : X ⊆ X₀ ∪ sites l) (hB : B ⊆ B')
    (hB' : B' ⊆ B ∪ (X₀ ∪ sites l)) : cmi (runAll l ρ) X C B' ≤ cmi ρ X₀ C B := by
  have h1 := cmi_runAll_le (A := X₀) (B := B) (C := C) hρ hl
    (fun m hm => disjoint_insert_left.mpr ⟨hlB m hm, hXB.mono_left (hl m hm)⟩)
    (fun m hm => disjoint_insert_left.mpr ⟨hlC m hm, hXC.mono_left (hl m hm)⟩)
  have hd : Disjoint (X₀ ∪ sites l) C := by
    refine disjoint_union_left.mpr ⟨hXC, disjoint_left.mpr fun i hi => ?_⟩
    obtain ⟨m, hm, rfl⟩ := mem_sites.mp hi
    exact hlC m hm
  have hY : B' \ B ⊆ X₀ ∪ sites l := fun i hi => by
    have h2 := mem_sdiff.mp hi
    exact (mem_union.mp (hB' h2.1)).resolve_left h2.2
  have h2 := cmi_chain_left (runAll l ρ) (B' \ B) X C B
  rw [union_sdiff_of_subset hB] at h2
  have h3 := cmi_nonneg (isDensity_runAll l hρ) (hd.mono_left hY) B
  have h4 := cmi_mono_left (isDensity_runAll l hρ) hd (union_subset hY hX) B
  linarith

/-- A measurement commutes with a list of measurements on other registers. -/
theorem run_runAll (m : Measurement R) {l : List (Measurement R)} (h : ∀ m' ∈ l, Disjoint m.supp m'.supp)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : m.run (runAll l ρ) = runAll l (m.run ρ) := by
  induction l generalizing ρ with
  | nil => rfl
  | cons m' l ih =>
    rw [runAll_cons, runAll_cons, ih (fun m'' h'' => h m'' (List.mem_cons_of_mem _ h'')),
      m.run_comm m' (h m' List.mem_cons_self)]

/-- The order of measurements on disjoint registers is irrelevant. -/
theorem runAll_perm {l l' : List (Measurement R)} (hp : l.Perm l')
    (h : l.Pairwise fun m m' => Disjoint m.supp m'.supp) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    runAll l ρ = runAll l' ρ := by
  induction hp generalizing ρ with
  | nil => rfl
  | cons m _ ih => exact ih (List.pairwise_cons.mp h).2 _
  | swap m m' l =>
    rw [runAll_cons, runAll_cons, runAll_cons, runAll_cons]
    have h1 := (List.pairwise_cons.mp h).1 m List.mem_cons_self
    rw [m'.run_comm m h1]
  | trans h1 _ ih1 ih2 =>
    rw [ih1 h, ih2 ((h1.pairwise_iff fun h2 => h2.symm).mp h)]

end Lists

/-! ### The sweep in register form -/

/-- One step of the sweep of Section 14.5 on one arc. The physical registers that leave the paired interval on
the left are `outer`, `left` and `inner`, in this order from the outside, and `left` is the set `P_L`. The
set `right` is `P_R`. The measurement around `P_R` acts on `dom`. Its record is written into `site`, with one
more letter for the case that the measurement is skipped. -/
structure ArcStep {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] where
  /-- The registers strictly left of `P_L`, which join the conditioner before the step. -/
  outer : Finset ι
  /-- The registers `P_L`. -/
  left : Finset ι
  /-- The removed registers strictly right of `P_L`, which join the conditioner after the step. -/
  inner : Finset ι
  /-- The registers `P_R`. -/
  right : Finset ι
  /-- The outcomes. -/
  Out : Type
  [fin : Fintype Out]
  /-- The measured registers. -/
  dom : Finset ι
  /-- The Kraus matrices. -/
  kraus : Out → Matrix (Part R dom) (Part R dom) ℂ
  sum_kraus : ∑ a, (kraus a)ᴴ * kraus a = 1
  /-- The register of the record. -/
  site : ι
  /-- The letters of the record. -/
  letter : Option Out → R site
  letter_injective : letter.Injective

attribute [instance] ArcStep.fin

section Sweeps
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {X Z I I' : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

namespace ArcStep

/-- The physical registers that leave the interval on the left. -/
def strip (s : ArcStep R) : Finset ι := s.outer ∪ s.left ∪ s.inner

/-- The measurement of the step without the coin. -/
def plain (s : ArcStep R) : Measurement R where
  Out := s.Out
  dom := s.dom
  kraus := s.kraus
  sum_kraus := s.sum_kraus
  site := s.site
  letter := fun a => s.letter (some a)

/-- The measurement that is performed: a fair coin decides whether it takes place. -/
def tossed (s : ArcStep R) : Measurement R where
  Out := Option s.Out
  dom := s.dom
  kraus := coin s.kraus
  sum_kraus := sum_coin s.sum_kraus
  site := s.site
  letter := s.letter

/-- Lemma 21 for a step with its geometry, see `sweep_advance`. The conditioner grows from `Z` to
`insert s.site (Z ∪ s.strip)`. -/
theorem cmi_tossed_le (s : ArcStep R) (hρ : IsDensity ρ) (hI : s.strip ∪ s.right ∪ s.dom ∪ I' ⊆ I)
    (hXI : Disjoint X I) (hZ : Disjoint s.dom Z) (hL : Disjoint s.dom s.strip)
    (hR : Disjoint s.dom s.right) (hi : s.site ∉ X ∪ Z ∪ I) {e e' : ℝ}
    (h1 : cmi ρ X (s.inner ∪ I') (Z ∪ s.outer ∪ s.left ∪ s.right) ≤ e)
    (h2 : cmi (s.plain.run ρ) X s.right (insert s.site (Z ∪ s.outer ∪ s.left)) ≤ e') :
    cmi (s.tossed.run ρ) X I' (insert s.site (Z ∪ s.strip)) ≤ (cmi ρ X I Z + e + e') / 2 := by
  have k1 : s.strip ⊆ I := fun x hx => hI (by simp [hx])
  have k2 : s.right ⊆ I := fun x hx => hI (by simp [hx])
  have k3 : s.dom ⊆ I := fun x hx => hI (by simp [hx])
  have k4 : I' ⊆ I := fun x hx => hI (by simp [hx])
  refine sweep_advance hρ s.sum_kraus s.letter_injective
    (fun a b h => Option.some_injective _ (s.letter_injective h))
    (union_subset (union_subset k1 k4) k3) hXI (hXI.mono_right k2) hZ hL hR ?_ h1 h2
  rw [mem_union, not_or]
  exact ⟨hi, fun h => hi (mem_union_right _ (k2 h))⟩

end ArcStep

/-- The state after `k` steps. -/
def sweepState (s : ℕ → ArcStep R) (ρ : Matrix (Joint R) (Joint R) ℂ) (k : ℕ) :
    Matrix (Joint R) (Joint R) ℂ := runAll ((List.range k).map fun j => (s j).tossed) ρ

/-- The conditioner after `k` steps: the initial one, the physical registers swept on the left, and the
records. -/
def sweepCond (s : ℕ → ArcStep R) (Z : Finset ι) (k : ℕ) : Finset ι :=
  Z ∪ (range k).biUnion fun j => insert (s j).site (s j).strip

@[simp] theorem sweepState_zero (s : ℕ → ArcStep R) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    sweepState s ρ 0 = ρ := rfl

theorem sweepState_succ (s : ℕ → ArcStep R) (ρ : Matrix (Joint R) (Joint R) ℂ) (k : ℕ) :
    sweepState s ρ (k + 1) = (s k).tossed.run (sweepState s ρ k) := by
  rw [sweepState, List.range_succ, List.map_append, List.map_singleton, runAll_concat]
  rfl

theorem isDensity_sweepState (s : ℕ → ArcStep R) (hρ : IsDensity ρ) (k : ℕ) :
    IsDensity (sweepState s ρ k) := isDensity_runAll _ hρ

omit [Fintype ι] in
@[simp] theorem sweepCond_zero (s : ℕ → ArcStep R) (Z : Finset ι) : sweepCond s Z 0 = Z := by
  simp [sweepCond]

omit [Fintype ι] in
theorem sweepCond_succ (s : ℕ → ArcStep R) (Z : Finset ι) (k : ℕ) :
    sweepCond s Z (k + 1) = insert (s k).site (sweepCond s Z k ∪ (s k).strip) := by
  rw [sweepCond, sweepCond, range_add_one, biUnion_insert, insert_union, union_insert,
    union_comm (s k).strip, ← union_assoc]

/-- The geometry of `n` steps of a sweep. The reference is `X`, the initial conditioner is `Z`, and the
paired interval before step `k` is `I k`. -/
structure SweepGeometry (s : ℕ → ArcStep R) (I : ℕ → Finset ι) (X Z : Finset ι) (n : ℕ) : Prop where
  reference : Disjoint X (I 0)
  conditioner : Disjoint Z (I 0)
  nested : ∀ k < n, (s k).strip ∪ (s k).right ∪ (s k).dom ∪ I (k + 1) ⊆ I k
  strip_next : ∀ k < n, Disjoint (s k).strip (I (k + 1))
  dom_next : ∀ k < n, Disjoint (s k).dom (I (k + 1))
  dom_strip : ∀ k < n, Disjoint (s k).dom (s k).strip
  dom_right : ∀ k < n, Disjoint (s k).dom (s k).right
  site_notMem : ∀ k < n, (s k).site ∉ X ∪ Z ∪ I 0
  site_ne : ∀ j k, j < k → k < n → (s j).site ≠ (s k).site

namespace SweepGeometry
variable {s : ℕ → ArcStep R} {I : ℕ → Finset ι} {n : ℕ} (G : SweepGeometry s I X Z n)
include G

omit [Fintype ι] in
theorem interval_subset {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : I k ⊆ I j := by
  induction k, hjk using Nat.le_induction with
  | base => exact subset_refl _
  | succ k hjk ih =>
    exact (subset_union_right.trans (G.nested k hk)).trans (ih (Nat.le_of_succ_le hk))

omit [Fintype ι] in
theorem parts_subset {k : ℕ} (hk : k < n) :
    (s k).strip ⊆ I k ∧ (s k).right ⊆ I k ∧ (s k).dom ⊆ I k ∧ I (k + 1) ⊆ I k :=
  ⟨fun x hx => G.nested k hk (by simp [hx]), fun x hx => G.nested k hk (by simp [hx]),
    fun x hx => G.nested k hk (by simp [hx]), fun x hx => G.nested k hk (by simp [hx])⟩

omit [Fintype ι] in
theorem site_notMem_interval {j k : ℕ} (hj : j < n) (hk : k ≤ n) : (s j).site ∉ I k := fun h =>
  G.site_notMem j hj (mem_union_right _ (G.interval_subset (Nat.zero_le k) hk h))

omit [Fintype ι] in
theorem disjoint_interval_sweepCond {k : ℕ} (hk : k ≤ n) : Disjoint (I k) (sweepCond s Z k) := by
  rw [sweepCond, disjoint_union_right, disjoint_biUnion_right]
  refine ⟨(G.conditioner.mono_right (G.interval_subset (Nat.zero_le k) hk)).symm, fun j hj => ?_⟩
  have hj := mem_range.mp hj
  refine disjoint_insert_right.mpr ⟨G.site_notMem_interval (hj.trans_le hk) hk, ?_⟩
  exact ((G.strip_next j (hj.trans_le hk)).mono_right (G.interval_subset hj hk)).symm

omit [Fintype ι] in
theorem site_notMem_sweepCond {k : ℕ} (hk : k < n) : (s k).site ∉ sweepCond s Z k := by
  have h0 := G.site_notMem k hk
  simp only [mem_union, not_or] at h0
  rw [sweepCond, mem_union, mem_biUnion, not_or]
  refine ⟨h0.1.2, ?_⟩
  rintro ⟨j, hj, h⟩
  have hj := mem_range.mp hj
  rcases mem_insert.mp h with h | h
  · exact G.site_ne j k hj hk h.symm
  · exact G.site_notMem_interval hk (hj.trans hk).le ((G.parts_subset (hj.trans hk)).1 h)

/-- **The iteration of Lemma 21, Eq. (357)**, with the hypotheses (352) stated for the current states. -/
theorem cmi_sweepState_le (hρ : IsDensity ρ) {e e' : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hec : ∀ k < n, e k + e' k ≤ c)
    (h1 : ∀ k < n, cmi (sweepState s ρ k) X ((s k).inner ∪ I (k + 1))
      (sweepCond s Z k ∪ (s k).outer ∪ (s k).left ∪ (s k).right) ≤ e k)
    (h2 : ∀ k < n, cmi ((s k).plain.run (sweepState s ρ k)) X (s k).right
      (insert (s k).site (sweepCond s Z k ∪ (s k).outer ∪ (s k).left)) ≤ e' k) :
    cmi (sweepState s ρ n) X (I n) (sweepCond s Z n) ≤ cmi ρ X (I 0) Z / 2 ^ n + c := by
  have h := halving (q := fun k => cmi (sweepState s ρ k) X (I k) (sweepCond s Z k))
    (ε := fun k => e k + e' k) hc hec fun k hk => ?_
  · simpa using h
  · have hX : Disjoint X (I k) := G.reference.mono_right (G.interval_subset (Nat.zero_le k) hk.le)
    have hs := G.site_notMem k hk
    simp only [mem_union, not_or] at hs
    have h3 := (s k).cmi_tossed_le (isDensity_sweepState s hρ k) (G.nested k hk) hX
      ((G.disjoint_interval_sweepCond hk.le).mono_left (G.parts_subset hk).2.2.1) (G.dom_strip k hk)
      (G.dom_right k hk) (by
        simp only [mem_union, not_or]
        exact ⟨⟨hs.1.1, G.site_notMem_sweepCond hk⟩, G.site_notMem_interval hk hk.le⟩) (h1 k hk) (h2 k hk)
    dsimp only
    rw [sweepState_succ, sweepCond_succ]
    linarith

/-- **The iteration of Lemma 21 with hypotheses on the original state.** The measurements `l` have been
performed before, for example those on the other arcs, and their records may be in the reference or in the
conditioner. For each step `k` the hypotheses are an estimate for the original state `ρ` with an outside
region `O k`, and one for the state after the measurement of this step alone, with an outside region
`O' k`. The outside regions contain the reference, the initial conditioner, the registers that were swept or
measured in earlier steps, and all registers measured by `l`. -/
theorem cmi_sweepState_le_of_original (hρ : IsDensity ρ) {l : List (Measurement R)} {O O' : ℕ → Finset ι}
    (hl : ∀ m ∈ l, m.site ∉ I 0) (hl' : ∀ m ∈ l, ∀ k < n, m.site ≠ (s k).site)
    (hO : ∀ k < n, X ∪ Z ∪ (s k).outer ∪ (range k).biUnion (fun j => (s j).strip ∪ (s j).dom) ⊆
      O k ∪ sites l) (hOl : ∀ k < n, ∀ m ∈ l, m.dom ⊆ O k)
    (hOd : ∀ k < n, Disjoint (O k) ((s k).inner ∪ I (k + 1) ∪ ((s k).left ∪ (s k).right)))
    (hO' : ∀ k < n, X ∪ Z ∪ (s k).outer ∪ (s k).left ∪
      (range k).biUnion (fun j => (s j).strip ∪ (s j).dom) ⊆ O' k ∪ sites l)
    (hOl' : ∀ k < n, ∀ m ∈ l, m.dom ⊆ O' k)
    (hOd' : ∀ k < n, Disjoint (O' k) (insert (s k).site ((s k).right ∪ (s k).dom)))
    {e e' : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hec : ∀ k < n, e k + e' k ≤ c)
    (h1 : ∀ k < n, cmi ρ (O k) ((s k).inner ∪ I (k + 1)) ((s k).left ∪ (s k).right) ≤ e k)
    (h2 : ∀ k < n, cmi ((s k).plain.run ρ) (O' k) (s k).right {(s k).site} ≤ e' k) :
    cmi (sweepState s (runAll l ρ) n) X (I n) (sweepCond s Z n) ≤
      cmi (runAll l ρ) X (I 0) Z / 2 ^ n + c := by
  -- the measurements before step `k`
  set L : ℕ → List (Measurement R) := fun k => l ++ (List.range k).map fun j => (s j).tossed with hL
  have hLs : ∀ k, sweepState s (runAll l ρ) k = runAll (L k) ρ := fun k => (runAll_append _ _ _).symm
  have hmem : ∀ k m, m ∈ L k → m ∈ l ∨ ∃ j < k, m = (s j).tossed := by
    intro k m hm
    rcases List.mem_append.mp hm with h | h
    · exact .inl h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨j, List.mem_range.mp hj, rfl⟩
  have hsl : ∀ k, sites l ⊆ sites (L k) := fun k i hi => by
    obtain ⟨m, hm, rfl⟩ := mem_sites.mp hi
    exact mem_sites.mpr ⟨m, List.mem_append_left _ hm, rfl⟩
  have hsj : ∀ k j, j < k → (s j).site ∈ sites (L k) := fun k j hj =>
    mem_sites.mpr ⟨(s j).tossed, List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), rfl⟩
  have hsI : ∀ k < n, ∀ m ∈ L k, m.site ∉ I 0 := by
    intro k hk m hm
    rcases hmem k m hm with h | ⟨j, hj, rfl⟩
    · exact hl m h
    · exact fun h => G.site_notMem_interval (hj.trans hk) (Nat.zero_le n) h
  have hdomI : ∀ j < n, (s j).dom ⊆ I 0 := fun j hj =>
    (G.parts_subset hj).2.2.1.trans (G.interval_subset (Nat.zero_le j) hj.le)
  have hdl : ∀ j < n, Disjoint (s j).dom (sites l) := fun j hj => disjoint_right.mpr fun i hi h => by
    obtain ⟨m, hm, rfl⟩ := mem_sites.mp hi
    exact hl m hm (hdomI j hj h)
  refine G.cmi_sweepState_le (isDensity_runAll l hρ) hc hec (fun k hk => ?_) fun k hk => ?_
  · -- the first hypothesis
    have hOd := hOd k hk
    have hI0 := G.interval_subset (Nat.zero_le k) hk.le
    have hO := hO k hk
    have hB : (s k).left ∪ (s k).right ⊆ I 0 :=
      (union_subset (((subset_union_right.trans subset_union_left : (s k).left ⊆ (s k).strip)).trans
        (G.parts_subset hk).1) (G.parts_subset hk).2.1).trans hI0
    have hC : (s k).inner ∪ I (k + 1) ⊆ I 0 :=
      (union_subset ((subset_union_right : (s k).inner ⊆ (s k).strip).trans (G.parts_subset hk).1)
        (G.parts_subset hk).2.2.2).trans hI0
    rw [hLs]
    refine (cmi_runAll_le_of_subset (B := (s k).left ∪ (s k).right) hρ (X₀ := O k) (fun m hm => ?_)
      (fun m hm h => hsI k hk m hm (hB h)) (fun m hm h => hsI k hk m hm (hC h))
      (hOd.mono_right subset_union_right) (hOd.mono_right subset_union_left) ?_ ?_ ?_).trans (h1 k hk)
    · rcases hmem k m hm with h | ⟨j, hj, rfl⟩
      · exact hOl k hk m h
      · intro i hi
        have hi' : i ∈ (s j).dom := hi
        refine (mem_union.mp (hO (mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_range.mpr hj, mem_union_right _ hi'⟩)))).resolve_right ?_
        exact disjoint_left.mp (hdl j (hj.trans hk)) hi'
    · exact ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hO).trans
        (union_subset_union_right (hsl k))
    · rw [union_assoc (sweepCond s Z k ∪ _)]
      exact subset_union_right
    · intro i hi
      simp only [mem_union, sweepCond, mem_biUnion, mem_range, mem_insert] at hi
      have hO' := hO.trans (union_subset_union_right (hsl k))
      rcases hi with ((((hi | ⟨j, hj, hi | hi⟩) | hi) | hi) | hi)
      · exact mem_union_right _ (hO' (by simp [hi]))
      · exact mem_union_right _ (mem_union_right _ (hi ▸ hsj k j hj))
      · exact mem_union_right _ (hO' (mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_range.mpr hj, mem_union_left _ hi⟩)))
      · exact mem_union_right _ (hO' (by simp [hi]))
      · exact mem_union_left _ (mem_union_left _ hi)
      · exact mem_union_left _ (mem_union_right _ hi)
  · -- the second hypothesis
    have hOd := hOd' k hk
    have hI0 := G.interval_subset (Nat.zero_le k) hk.le
    have hO := hO' k hk
    have hsk := G.site_notMem_interval hk (Nat.zero_le n)
    have hdom : ∀ m ∈ L k, m.dom ⊆ O' k := by
      intro m hm
      rcases hmem k m hm with h | ⟨j, hj, rfl⟩
      · exact hOl' k hk m h
      · intro i hi
        have hi' : i ∈ (s j).dom := hi
        refine (mem_union.mp (hO (mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_range.mpr hj, mem_union_right _ hi'⟩)))).resolve_right ?_
        exact disjoint_left.mp (hdl j (hj.trans hk)) hi'
    have hne : ∀ m ∈ L k, m.site ≠ (s k).site := by
      intro m hm
      rcases hmem k m hm with h | ⟨j, hj, rfl⟩
      · exact hl' m h k hk
      · exact G.site_ne j k hj hk
    have hcomm : ∀ m ∈ L k, Disjoint (s k).plain.supp m.supp := by
      intro m hm
      have h3 : Disjoint (O' k) (insert (s k).site (s k).dom) :=
        hOd.mono_right (insert_subset_insert _ subset_union_right)
      refine disjoint_insert_right.mpr ⟨?_, (h3.mono_left (hdom m hm)).symm⟩
      intro h
      rcases mem_insert.mp h with h | h
      · exact hne m hm h
      · exact hsI k hk m hm (hdomI k hk h)
    rw [hLs, run_runAll _ hcomm]
    refine (cmi_runAll_le_of_subset (B := {(s k).site}) ((s k).plain.isDensity_run hρ) (X₀ := O' k) hdom
      (fun m hm h => hne m hm (mem_singleton.mp h))
      (fun m hm h => hsI k hk m hm (((G.parts_subset hk).2.1.trans hI0) h))
      (hOd.mono_right (singleton_subset_iff.mpr (mem_insert_self _ _)))
      (hOd.mono_right (subset_union_left.trans (subset_insert _ _))) ?_ ?_ ?_).trans (h2 k hk)
    · exact ((subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        subset_union_left))).trans hO).trans (union_subset_union_right (hsl k))
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · intro i hi
      simp only [mem_union, sweepCond, mem_biUnion, mem_range, mem_insert] at hi
      have hO' := hO.trans (union_subset_union_right (hsl k))
      rcases hi with (hi | (((hi | ⟨j, hj, hi | hi⟩) | hi) | hi))
      · exact mem_union_left _ (mem_singleton.mpr hi)
      · exact mem_union_right _ (hO' (by simp [hi]))
      · exact mem_union_right _ (mem_union_right _ (hi ▸ hsj k j hj))
      · exact mem_union_right _ (hO' (mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_range.mpr hj, mem_union_left _ hi⟩)))
      · exact mem_union_right _ (hO' (by simp [hi]))
      · exact mem_union_right _ (hO' (by simp [hi]))

end SweepGeometry

end Sweeps

end Reg

end GibbsDepth
