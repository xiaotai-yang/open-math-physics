import LocalExpectations.InstrumentComparison
import LocalExpectations.InfluenceSized
import LocalExpectations.ExplicitStatements
import LocalExpectations.BranchListsSized
import LocalExpectations.PropositionOne
import LocalExpectations.BoundaryCostSized

/-!
# Proposition 1 for a local instrument, with explicit sizes

This file is InstrumentComparison.lean with explicit constants, for the temperature dependence of Eq. (6).

**Lemma 6 for balls.** InstrumentComparison.lean takes Lemma 6 (Eq. (50)) from `LocalInfluence.condVar_le`,
whose constant is exponential in the influence constant. Here Lemma 6 is the hypothesis
`BoundaryCost pos π (a (1 + b)) E₀` of ExplicitStatements.lean: the variance in a ball of radius `ℓ` costs at
most `e^{a (1 + b) ℓ + E₀}` times the one-site variances in the ball of radius `4 ℓ`. The sums of Eq. (51)
then count the terms within the radius `4 ℓ`, which changes only constant factors
(`sum_weighted_condVar_le_ball`).

**The levels of Lemma 8.** The level `j` of the energy terms and of the jumps has a radius `ℓ_j ≥ s` and the
weight `e^{-c ℓ_j log ℓ_j}`, and its cost is at most a constant times `e^{(a (1 + b) + 8) ℓ_j}`. If
`a (1 + b) + 9 ≤ c log s`, the sum over the levels of these products is at most one (`levelDecay_le`). This is
the condition `C₀ (1 + b) ≤ log s`, with `C₀` that depends only on the range and on `a`.

**The lower bounds** of the conditional probabilities and of the weights need only the bound `T₁` of the
changes of the log weights under a change of one label (`exp_le_heatBath_of_single`,
`exp_le_weight_of_single`).

**The results.**
* `exists_instrument_comparison_ball`: the comparison (16) with the explicit constant `sizedConst`.
* `sizedConst_le`: `sizedConst ≤ exp (m^e')` if all given numbers are at most `m^e`; `e'` depends only on `a`
  and `e`.
* `exists_instrument_comparison_sized`: both together, in the form of `exists_goodMeasurement`.
* `exists_good_sized_of_boundaryCost`: the statement `exists_good_sized` from the statement
  `exists_boundaryCost` (Lemma 6 for the measurement) and the clusters of `exists_branch_clusters_sized`.
* `exists_good_sized`: the same with `exists_boundaryCost` of BoundaryCostSized.lean.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace LocalExpectations

open InstrumentComparison LocalMeasurement

namespace InstrumentComparisonSized

/-! ### Lemma 6 for balls, summed with weights -/

section Ball
variable {L : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {pos : I → Site L} {π : (I → Fin 2) → ℝ} {a E₀ : ℝ}

/-- **Eq. (51) for balls.** Lemma 6 in the form `BoundaryCost`, summed over a weighted family of balls. -/
theorem sum_weighted_condVar_le_ball (hπ : ∀ z, 0 < π z) (hBC : BoundaryCost pos π a E₀) {τ : Type*}
    [Fintype τ] (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) (c : τ → Site L) (ρ : ℕ) {V : ℝ}
    (hV : ∀ i, ∑ t with Site.dist (c t) (pos i) ≤ 4 * ρ, w t ≤ V) (f : (I → Fin 2) → ℝ) :
    ∑ t, w t * condVar π ({i | Site.dist (c t) (pos i) ≤ ρ} : Finset I) f ≤
      V * Real.exp (a * ρ + E₀) * ∑ i, condVar π {i} f := by
  set E := Real.exp (a * ρ + E₀) with hE
  have hcv : ∀ i, 0 ≤ condVar π {i} f := fun i => condVar_nonneg hπ {i} f
  have h1 : ∀ t, condVar π ({i | Site.dist (c t) (pos i) ≤ ρ} : Finset I) f ≤
      E * ∑ i, if Site.dist (c t) (pos i) ≤ 4 * ρ then condVar π {i} f else 0 := fun t => by
    rw [← Finset.sum_filter]
    exact hBC (c t) ρ f
  calc ∑ t, w t * condVar π ({i | Site.dist (c t) (pos i) ≤ ρ} : Finset I) f
      ≤ ∑ t, w t * (E * ∑ i, if Site.dist (c t) (pos i) ≤ 4 * ρ then condVar π {i} f else 0) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h1 t) (hw t)
    _ = E * ∑ i, condVar π {i} f * ∑ t with Site.dist (c t) (pos i) ≤ 4 * ρ, w t := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
    _ ≤ E * ∑ i, condVar π {i} f * V :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV i) (hcv i))
          (Real.exp_pos _).le
    _ = V * E * ∑ i, condVar π {i} f := by rw [← Finset.sum_mul]; ring

end Ball

/-! ### Lower bounds from the single differences -/

section Single
variable {I : Type*} [Fintype I] [DecidableEq I] {π : (I → Fin 2) → ℝ} {T₁ : ℝ}

omit [Fintype I] in
/-- Every conditional probability of one digit is at least `e^{-(T₁ + log 2)}` if a change of one digit
changes `log π` by at most `T₁`. -/
theorem exp_le_heatBath_of_single (hπ : ∀ z, 0 < π z)
    (h1 : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T₁) (i : I) (z : I → Fin 2)
    (a : Fin 2) : Real.exp (-(T₁ + Real.log 2)) ≤ heatBath π i z a := by
  have h0 := hπ (Function.update z i a)
  have hb : ∀ c, π (Function.update z i c) ≤ Real.exp T₁ * π (Function.update z i a) := fun c => by
    have h2 := (abs_le.mp (h1 i (Function.update z i a) c)).2
    rw [Function.update_idem] at h2
    rw [← Real.exp_log (hπ (Function.update z i c)), ← Real.exp_log h0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsum : ∑ c, π (Function.update z i c) ≤ 2 * Real.exp T₁ * π (Function.update z i a) := by
    rw [Fin.sum_univ_two]
    linarith [hb 0, hb 1]
  have hpos : 0 < ∑ c, π (Function.update z i c) := Finset.sum_pos (fun c _ => hπ _) ⟨a, mem_univ a⟩
  rw [heatBath, le_div_iff₀ hpos]
  calc Real.exp (-(T₁ + Real.log 2)) * ∑ c, π (Function.update z i c)
      ≤ Real.exp (-(T₁ + Real.log 2)) * (2 * Real.exp T₁ * π (Function.update z i a)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = π (Function.update z i a) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log two_pos]
        field_simp

/-- Every weight is at least `e^{-(T₁ + log 2) d}`, where `d` is the number of digits. -/
theorem exp_le_weight_of_single (hπ : ∀ z, 0 < π z)
    (h1 : ∀ i z a, |Real.log (π (Function.update z i a)) - Real.log (π z)| ≤ T₁) (hsum : ∑ z, π z = 1)
    (z : I → Fin 2) : Real.exp (-((T₁ + Real.log 2) * Fintype.card I)) ≤ π z := by
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_max_image univ π univ_nonempty
  have h0 : 1 ≤ 2 ^ Fintype.card I * π z₀ := by
    calc (1 : ℝ) = ∑ y, π y := hsum.symm
      _ ≤ ∑ _y : I → Fin 2, π z₀ := Finset.sum_le_sum fun y _ => hz₀ y (mem_univ y)
      _ = 2 ^ Fintype.card I * π z₀ := by
          rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have key : ∀ S : Finset I, Real.log (π z₀) - T₁ * #S ≤ Real.log (π (S.piecewise z z₀)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.piecewise_insert, card_insert_of_notMem ha]
      have h2 := (abs_le.mp (h1 a (S.piecewise z z₀) (z a))).1
      push_cast
      linarith
  have h2 := key univ
  rw [Finset.piecewise_univ, card_univ] at h2
  have h3 : -(Fintype.card I * Real.log 2) ≤ Real.log (π z₀) := by
    have h4 := Real.log_le_log one_pos h0
    rw [Real.log_one, Real.log_mul (by positivity) (hπ z₀).ne', Real.log_pow] at h4
    linarith
  rw [← Real.exp_log (hπ z)]
  exact Real.exp_le_exp.mpr (by nlinarith)

end Single

/-! ### The three groups of hypotheses with balls -/

section Structures
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}
  (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
  (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) {T : ℕ} {a E₀ : ℝ} {N₀ : ℕ} {c : ℝ}

/-- **The hypotheses (K)** for the parts of the energy terms, with Lemma 6 for balls. -/
theorem energyTerms_ball (hpos : ∀ x, pos (copy x) = x) (hT : 𝒮.rounds.length ≤ T)
    (hπ : ∀ z, 0 < (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)
    (hBC : BoundaryCost (fun i : Fl => pos i)
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) a E₀)
    (x : Finset (Site L) → Site L) (D : Finset (Site L) → ℕ → Op (Site L) 2)
    (hD : ∀ Z, (Z.Nonempty → x Z ∈ Z) ∧
      ∑ j ∈ range (G.p + 1), D Z j = energyPart (gibbsOf H) (H.term Z) ∧ (∀ j, (D Z j).IsHermitian) ∧
      (∀ j ≤ G.p, SupportedOn (if Z.Nonempty ∧ H.term Z ≠ 0 then thicken {x Z} (partRadius G j) else ∅)
        (frame G H * D Z j * (frame G H)ᴴ)) ∧
      ∀ j ≤ G.p, ‖D Z j‖ ≤ levelWeight G c j * ‖H.term Z‖ ∧
        ‖theta (gibbsOf H) (D Z j)‖ ≤ levelWeight G c j * ‖H.term Z‖) :
    EnergyTerms (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun t : Finset (Site L) × Fin (G.p + 1) => D t.1 t.2)
      (fun t => if t.1.Nonempty ∧ H.term t.1 ≠ 0 then nearFlags pos Fl (x t.1) (partRadius G t.2 + T * r)
        else ∅)
      (fun t => levelWeight G c t.2 * ‖H.term t.1‖)
      (∑ j : Fin (G.p + 1), levelWeight G c j * (b * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀))) where
  sum_eq := by
    show (Gibbs.Energy.ofHermitian H.energy (energy_isHermitian H)).mat = _
    rw [Gibbs.Energy.ofHermitian_mat, ← sum_energyPart_term H, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Z _ => ?_
    exact ((Fin.sum_univ_eq_sum_range (fun j => D Z j) (G.p + 1)).trans (hD Z).2.1).symm
  hermitian t := (hD t.1).2.2.1 t.2
  blind t := by
    have hs := (hD t.1).2.2.2.1 t.2 (Nat.lt_succ_iff.mp t.2.isLt)
    by_cases hg : t.1.Nonempty ∧ H.term t.1 ≠ 0
    · rw [if_pos hg] at hs ⊢
      exact blind_kron_one G H 𝒮 copy hpos hT hs
    · rw [if_neg hg] at hs ⊢
      exact blind_kron_one_of_support G H 𝒮 copy hpos hT hs fun i ⟨y, hy, _⟩ => absurd hy (notMem_empty y)
  norm_le t := ((hD t.1).2.2.2.2 t.2 (Nat.lt_succ_iff.mp t.2.isLt)).1
  theta_le t := ((hD t.1).2.2.2.2 t.2 (Nat.lt_succ_iff.mp t.2.isLt)).2
  sum_le f := by
    set π := (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)
    have key : ∀ j : Fin (G.p + 1), ∑ Z, levelWeight G c j * ‖H.term Z‖ *
        condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
          else ∅) f ≤
          levelWeight G c j * (b * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀) * ∑ i, condVar π {i} f) := by
      intro j
      have hw := sum_weighted_condVar_le_ball hπ hBC (τ := Finset (Site L))
        (fun Z => if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0)
        (fun Z => ite_nonneg (norm_nonneg _) le_rfl) x (partRadius G j + T * r)
        (fun i => sum_term_le H x (fun Z hZ => (hD Z).1 hZ) (pos i) _) f
      calc ∑ Z, levelWeight G c j * ‖H.term Z‖ *
            condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
              else ∅) f =
          levelWeight G c j * ∑ Z, (if Z.Nonempty ∧ H.term Z ≠ 0 then ‖H.term Z‖ else 0) *
            condVar π (nearFlags pos Fl (x Z) (partRadius G j + T * r)) f := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ => ?_
            by_cases hg : Z.Nonempty ∧ H.term Z ≠ 0
            · simp only [if_pos hg]
              ring
            · simp only [if_neg hg, condVar_empty hπ, mul_zero, zero_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hw (levelWeight_nonneg G c j)
    calc ∑ t : Finset (Site L) × Fin (G.p + 1), levelWeight G c t.2 * ‖H.term t.1‖ *
          condVar π (if t.1.Nonempty ∧ H.term t.1 ≠ 0 then nearFlags pos Fl (x t.1) (partRadius G t.2 + T * r)
            else ∅) f =
        ∑ j : Fin (G.p + 1), ∑ Z, levelWeight G c j * ‖H.term Z‖ *
          condVar π (if Z.Nonempty ∧ H.term Z ≠ 0 then nearFlags pos Fl (x Z) (partRadius G j + T * r)
            else ∅) f := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => key j
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-- **The hypotheses (A)** for the parts of the filtered Pauli jumps, with Lemma 6 for balls. -/
theorem jumpParts_ball (hpos : ∀ x, pos (copy x) = x) (hT : 𝒮.rounds.length ≤ T)
    (hπ : ∀ z, 0 < (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)
    (hBC : BoundaryCost (fun i : Fl => pos i)
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) a E₀)
    (Dj : Site L × Fin 3 → ℕ → ℝ → Op (Site L) 2) (hDj : ∀ k, LocalizedJump H G k.1 (pauliAt k) c (Dj k)) :
    JumpParts (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun k : Site L × Fin 3 => pauliAt k) (fun k (j : Fin (G.p + 1)) v => Dj k j v)
      (fun k j => nearFlags pos Fl k.1 (partRadius G j + T * r)) (fun j => levelWeight G c j)
      (fun j => 3 * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀)) where
  sum_eq k v := ((hDj k).sum_eq v).trans (Fin.sum_univ_eq_sum_range (fun j => Dj k j v) (G.p + 1)).symm
  blind k j v := blind_kron_one G H 𝒮 copy hpos hT ((hDj k).supp j (Nat.lt_succ_iff.mp j.isLt) v)
  bound k j := by
    show FilterBound _ (Dj k (j : ℕ)) _
    by_cases hj : (j : ℕ) = 0
    · rw [levelWeight, if_pos hj]
      have e : Dj k (j : ℕ) = Dj k 0 := by rw [hj]
      rw [e]
      exact (hDj k).first
    · rw [levelWeight, if_neg hj]
      exact (hDj k).later j (Nat.one_le_iff_ne_zero.mpr hj) (Nat.lt_succ_iff.mp j.isLt)
  sum_le j f := by
    have hw := sum_weighted_condVar_le_ball hπ hBC (τ := Site L × Fin 3) (fun _ => 1) (fun _ => zero_le_one)
      (fun k => k.1) (partRadius G j + T * r) (fun i => sum_one_pauli_le (pos i) _) f
    simp only [one_mul] at hw
    exact hw

/-- **The hypotheses (R)** for the blank registers, with Lemma 6 for balls. -/
theorem blankParts_ball (hT : 𝒮.rounds.length ≤ T) (hN : ∀ x, #{w | pos w = x} ≤ N₀) {T₁ : ℝ}
    (hπ : ∀ z, 0 < (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)
    (h1 : ∀ i z a,
      |Real.log ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) (Function.update z i a)) -
        Real.log ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)| ≤ T₁)
    (hBC : BoundaryCost (fun i : Fl => pos i)
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) a E₀) :
    BlankParts (gibbsOf H) (instrumentMeasurement G H 𝒮 copy hcopy) (fullCircuit G H 𝒮 copy) (labOf copy Fl)
      (fun e : OffCopy copy => nearFlags pos Fl (pos e) (T * r)) (N₀ * (2 * (T * r) + 1) ^ 2)
      (T₁ + Real.log 2)
      (N₀ * (2 * ((4 * (T * r) : ℕ) : ℝ) + 1) ^ 2 * Real.exp (a * ((T * r : ℕ) : ℝ) + E₀)) where
  blind_proj e := blind_one_kron G H 𝒮 copy hT (supportedOn_bitProj e)
  blind_flip e := blind_one_kron G H 𝒮 copy hT (supportedOn_bitFlip e)
  card_le e := card_nearFlags_le hN Fl (pos e) (T * r)
  sum_le f := by
    have hw := sum_weighted_condVar_le_ball hπ hBC (τ := OffCopy copy) (fun _ => 1) (fun _ => zero_le_one)
      (fun e => pos e.1) (T * r) (fun i => sum_one_off_le hN copy (pos i) _) f
    simp only [one_mul] at hw
    exact hw
  cond_ge i z a := exp_le_heatBath_of_single hπ h1 i z a

end Structures


/-! ### The sums over the levels are at most one -/

/-- The radius of the level `j` is at least `j + 1` and at least the size of the cells. -/
theorem partRadius_ge {L R : ℕ} (G : Scales L R) {j : ℕ} (hj : j ≤ G.p) :
    j + 1 ≤ partRadius G j ∧ G.s ≤ partRadius G j := by
  have h1 := G.len_le_side hj
  have h2 := G.s_le_side j
  have h3 : j < G.M ^ j := Nat.lt_pow_self (by have := G.hM; omega)
  have h4 : G.M ^ j ≤ G.len j := by rw [Scales.len]; exact Nat.le_mul_of_pos_right _ G.s_pos
  rw [partRadius]
  constructor <;> omega

theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
  linarith

/-- **The levels of Lemma 8 pay for their cost.** If `C' + 1 ≤ c log s`, then the sum over the levels of
`e^{C' ℓ_j} e^{-c ℓ_j log ℓ_j}` is at most one. -/
theorem levelDecay_le {L R : ℕ} (G : Scales L R) {c C' : ℝ} (hc : 0 < c) (h : C' + 1 ≤ c * Real.log G.s) :
    ∑ j ∈ range (G.p + 1), Real.exp (C' * partRadius G j) *
      Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ 1 := by
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hterm : ∀ j ∈ range (G.p + 1), Real.exp (C' * partRadius G j) *
      Real.exp (-c * (partRadius G j * Real.log (partRadius G j))) ≤ (1 / 2) ^ (j + 1) := by
    intro j hj
    obtain ⟨h1, h2⟩ := partRadius_ge G (Nat.lt_succ_iff.mp (mem_range.mp hj))
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = partRadius G j := ⟨_, rfl⟩
    rw [← hℓdef]
    have hℓ : (G.s : ℝ) ≤ ℓ := by rw [hℓdef]; exact_mod_cast h2
    have hℓj : (j : ℝ) + 1 ≤ ℓ := by rw [hℓdef]; exact_mod_cast h1
    have hlog : Real.log G.s ≤ Real.log ℓ := Real.log_le_log (by linarith) hℓ
    have hℓ0 : 0 ≤ ℓ := by linarith
    have h4 : (C' + 1) * ℓ ≤ c * (ℓ * Real.log ℓ) := by
      calc (C' + 1) * ℓ ≤ (c * Real.log G.s) * ℓ := mul_le_mul_of_nonneg_right h hℓ0
        _ ≤ (c * Real.log ℓ) * ℓ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hc.le) hℓ0
        _ = c * (ℓ * Real.log ℓ) := by ring
    rw [← Real.exp_add]
    have h3 : C' * ℓ + -c * (ℓ * Real.log ℓ) ≤ (j + 1 : ℕ) * (-1 : ℝ) := by push_cast; linarith
    calc Real.exp (C' * ℓ + -c * (ℓ * Real.log ℓ)) ≤ Real.exp ((j + 1 : ℕ) * (-1 : ℝ)) :=
          Real.exp_le_exp.mpr h3
      _ = Real.exp (-1) ^ (j + 1) := Real.exp_nat_mul _ _
      _ ≤ (1 / 2) ^ (j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half _
  calc _ ≤ ∑ j ∈ range (G.p + 1), (1 / 2 : ℝ) ^ (j + 1) := Finset.sum_le_sum hterm
    _ = 1 / 2 * ∑ j ∈ range (G.p + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 1 / 2 * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 1 := by norm_num

/-- `(8 R + 1)² e^{a R + E₀} ≤ 2 e^{(a + 8) u + E₀ + 1} e^{(a + 8) ℓ}` for `R = ℓ + u`. -/
theorem ball_term_le {ℓ u a E₀ : ℝ} (hℓ : 0 ≤ ℓ) (hu : 0 ≤ u) :
    (2 * (4 * (ℓ + u)) + 1) ^ 2 * Real.exp (a * (ℓ + u) + E₀) ≤
      2 * Real.exp ((a + 8) * u + E₀ + 1) * Real.exp ((a + 8) * ℓ) := by
  set x := 2 * (4 * (ℓ + u)) + 1 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x ^ 2 ≤ 2 * Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx0]
  calc x ^ 2 * Real.exp (a * (ℓ + u) + E₀) ≤ 2 * Real.exp x * Real.exp (a * (ℓ + u) + E₀) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp ((a + 8) * u + E₀ + 1) * Real.exp ((a + 8) * ℓ) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-! ### The constants -/

/-- The cost `e^{(a + 8) T r + E₀ + 1}` of the cone of the dilation. -/
def coneBall (a E₀ : ℝ) (T r : ℕ) : ℝ := Real.exp ((a + 8) * ((T * r : ℕ) : ℝ) + E₀ + 1)

/-- The cost of the level zero of Lemma 8, whose radius is at most `2600 M s`. -/
def zeroBall (a : ℝ) (M s : ℕ) : ℝ := Real.exp ((a + 8) * ((2600 * (M * s) : ℕ) : ℝ))

/-- The bound for the constant `G_K` of the energy terms. -/
def termBall (b a E₀ : ℝ) (M s T r : ℕ) : ℝ := max b 0 * (2 * coneBall a E₀ T r) * (8 * zeroBall a M s + 1)

/-- The bound for `∑_ℓ η_ℓ √G_ℓ` of the jumps. -/
def jumpBall (a E₀ : ℝ) (M s T r : ℕ) : ℝ := 3 * (2 * coneBall a E₀ T r) * (8 * zeroBall a M s + 1)

/-- The constant `G_R` of the blank registers. -/
def blankBall (a E₀ : ℝ) (N₀ T r : ℕ) : ℝ :=
  N₀ * (2 * ((4 * (T * r) : ℕ) : ℝ) + 1) ^ 2 * Real.exp (a * ((T * r : ℕ) : ℝ) + E₀)

/-- The constant of the comparison (16), for the coefficient `a` and the constant `E₀` of Lemma 6. -/
def compBall (b a E₀ T₁ : ℝ) (M s N₀ T r : ℕ) : ℝ :=
  N₀ * (12 * ((4 * termBall b a E₀ M s T r +
    (2 * (((N₀ * (2 * (T * r) + 1) ^ 2 : ℕ) : ℝ) * (T₁ + Real.log 2)) + 4) * blankBall a E₀ N₀ T r +
      2 * blankBall a E₀ N₀ T r * Real.log (N₀ + 1)) / Real.log 2 + 2 * blankBall a E₀ N₀ T r) +
    4 * jumpBall a E₀ M s T r ^ 2 / Real.log 2)

theorem coneBall_pos (a E₀ : ℝ) (T r : ℕ) : 0 < coneBall a E₀ T r := Real.exp_pos _

theorem zeroBall_pos (a : ℝ) (M s : ℕ) : 0 < zeroBall a M s := Real.exp_pos _

theorem blankBall_nonneg (a E₀ : ℝ) (N₀ T r : ℕ) : 0 ≤ blankBall a E₀ N₀ T r := by
  unfold blankBall
  positivity

theorem termBall_nonneg (b a E₀ : ℝ) (M s T r : ℕ) : 0 ≤ termBall b a E₀ M s T r := by
  have h1 := coneBall_pos a E₀ T r
  have h2 := zeroBall_pos a M s
  unfold termBall
  exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)

theorem jumpBall_nonneg (a E₀ : ℝ) (M s T r : ℕ) : 0 ≤ jumpBall a E₀ M s T r := by
  have h1 := coneBall_pos a E₀ T r
  have h2 := zeroBall_pos a M s
  unfold jumpBall
  exact mul_nonneg (by linarith) (by linarith)

theorem compBall_nonneg (b a E₀ T₁ : ℝ) (M s N₀ T r : ℕ) (hT₁ : 0 ≤ T₁) :
    0 ≤ compBall b a E₀ T₁ M s N₀ T r := by
  have h1 := termBall_nonneg b a E₀ M s T r
  have h2 := blankBall_nonneg a E₀ N₀ T r
  have h3 := jumpBall_nonneg a E₀ M s T r
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : 0 ≤ Real.log ((N₀ : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  unfold compBall
  positivity

/-! ### The sums over the levels for the energy terms and the jumps -/

theorem termLevels_ball {L R : ℕ} (G : Scales L R) {M s : ℕ} (hM : G.M = M) (hs : G.s ≤ s) {b a E₀ c : ℝ}
    (T r : ℕ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hc : 0 < c) (hdec : a + 9 ≤ c * Real.log G.s) :
    ∑ j : Fin (G.p + 1), levelWeight G c j * (b * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀)) ≤ termBall b a E₀ M s T r := by
  have hu0 : (0 : ℝ) ≤ ((T * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcone := coneBall_pos a E₀ T r
  have hF : ∀ j, b * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀) ≤
        b * (2 * coneBall a E₀ T r) * Real.exp ((a + 8) * partRadius G j) := fun j => by
    have e1 : ((4 * (partRadius G j + T * r) : ℕ) : ℝ) = 4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) := by
      push_cast; ring
    have e2 : ((partRadius G j + T * r : ℕ) : ℝ) = (partRadius G j : ℝ) + ((T * r : ℕ) : ℝ) := by
      push_cast; ring
    have h := ball_term_le (a := a) (E₀ := E₀) (Nat.cast_nonneg (partRadius G j)) hu0
    rw [e1, e2, coneBall]
    calc b * (2 * (4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ))) + 1) ^ 2 *
          Real.exp (a * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + E₀) =
        b * ((2 * (4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ))) + 1) ^ 2 *
          Real.exp (a * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + E₀)) := by ring
      _ ≤ b * (2 * Real.exp ((a + 8) * ((T * r : ℕ) : ℝ) + E₀ + 1) * Real.exp ((a + 8) * partRadius G j)) :=
          mul_le_mul_of_nonneg_left h hb
      _ = _ := by ring
  have h1 := levelSum_le G (c := c) (C' := a + 8) (Q := b * (2 * coneBall a E₀ T r))
    (mul_nonneg hb (by linarith)) (levelDecay_le G hc (by linarith)) _ hF
  refine h1.trans ?_
  have he0 : Real.exp ((a + 8) * partRadius G 0) ≤ zeroBall a M s := by
    rw [zeroBall]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast partRadius_zero_le G hM hs
  rw [termBall]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by linarith)
    (by positivity) (mul_nonneg (le_max_right _ _) (by linarith))

theorem jumpLevels_ball {L R : ℕ} (G : Scales L R) {M s : ℕ} (hM : G.M = M) (hs : G.s ≤ s) {a E₀ c : ℝ}
    (T r : ℕ) (ha : 0 ≤ a) (hE₀ : 0 ≤ E₀) (hc : 0 < c) (hdec : a + 9 ≤ c * Real.log G.s) :
    ∑ j : Fin (G.p + 1), levelWeight G c j * √(3 * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀)) ≤ jumpBall a E₀ M s T r := by
  have hu0 : (0 : ℝ) ≤ ((T * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcone := coneBall_pos a E₀ T r
  have hF : ∀ j, √(3 * (2 * ((4 * (partRadius G j + T * r) : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (a * ((partRadius G j + T * r : ℕ) : ℝ) + E₀)) ≤
        3 * (2 * coneBall a E₀ T r) * Real.exp ((a + 8) * partRadius G j) := fun j => by
    have e1 : ((4 * (partRadius G j + T * r) : ℕ) : ℝ) = 4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) := by
      push_cast; ring
    have e2 : ((partRadius G j + T * r : ℕ) : ℝ) = (partRadius G j : ℝ) + ((T * r : ℕ) : ℝ) := by
      push_cast; ring
    have hℓ := (Nat.cast_nonneg (partRadius G j) : (0 : ℝ) ≤ _)
    have h := ball_term_le (a := a) (E₀ := E₀) hℓ hu0
    rw [e1, e2, coneBall]
    obtain ⟨y, hy⟩ : ∃ y, y = (2 * (4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ))) + 1) ^ 2 *
        Real.exp (a * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + E₀) := ⟨_, rfl⟩
    have hy1 : 1 ≤ y := by
      have h3 : (1 : ℝ) ≤ (2 * (4 * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ))) + 1) ^ 2 :=
        one_le_pow₀ (by linarith)
      have h4 : 1 ≤ Real.exp (a * ((partRadius G j : ℝ) + ((T * r : ℕ) : ℝ)) + E₀) :=
        Real.one_le_exp (by positivity)
      rw [hy]
      nlinarith
    have h' : y ≤ 2 * Real.exp ((a + 8) * ((T * r : ℕ) : ℝ) + E₀ + 1) * Real.exp ((a + 8) * partRadius G j) :=
      hy ▸ h
    rw [mul_assoc, ← hy]
    calc √(3 * y) ≤ 3 * y := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
      _ ≤ 3 * (2 * Real.exp ((a + 8) * ((T * r : ℕ) : ℝ) + E₀ + 1) * Real.exp ((a + 8) * partRadius G j)) :=
          mul_le_mul_of_nonneg_left h' (by norm_num)
      _ = _ := by ring
  have h1 := levelSum_le G (c := c) (C' := a + 8) (Q := 3 * (2 * coneBall a E₀ T r)) (by linarith)
    (levelDecay_le G hc (by linarith)) _ hF
  refine h1.trans ?_
  have he0 : Real.exp ((a + 8) * partRadius G 0) ≤ zeroBall a M s := by
    rw [zeroBall]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact_mod_cast partRadius_zero_le G hM hs
  rw [jumpBall]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-! ### The comparison for fixed parts -/

section Core
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W] {pos : W → Site L}
  {Fl : Finset W} {κ : ℝ} {r : ℕ}

/-- **The comparison (16)** for the measurement of a local instrument, with Lemma 6 for balls in the form
`BoundaryCost` and the single differences at most `T₁`. -/
theorem comparison_of_parts_ball (G : Scales L R) (H : Interaction L 2 R b) (𝒮 : Instrument W 2 pos Fl κ r)
    (copy : Site L ↪ W) (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank) {M s N₀ T : ℕ}
    {T₁ a E₀ c₁ c₂ : ℝ} (ha : 0 ≤ a) (hE₀ : 0 ≤ E₀) (hT₁ : 0 ≤ T₁) (hM : G.M = M) (hs : G.s ≤ s)
    (hpos : ∀ x, pos (copy x) = x) (hT : 𝒮.rounds.length ≤ T) (hN : ∀ x, #{w | pos w = x} ≤ N₀)
    (hπ : ∀ z, 0 < (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)
    (h1 : ∀ i z a,
      |Real.log ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) (Function.update z i a)) -
        Real.log ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z)| ≤ T₁)
    (hBC : BoundaryCost (fun i : Fl => pos i)
      ((instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H)) a E₀)
    (hterm : ∀ (x : Site L) (X : Finset (Site L)) (h : Op (Site L) 2), x ∈ X → DiamLE X R → SupportedOn X h →
      h.IsHermitian → ∃ D, LocalizedTerm H G x h c₁ D)
    (hjump : ∀ p : Site L × Fin 3, ∃ D, LocalizedJump H G p.1 (pauliAt p) c₂ D) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd₁ : a + 9 ≤ c₁ * Real.log G.s) (hd₂ : a + 9 ≤ c₂ * Real.log G.s) {t : ℝ} (ht : 0 ≤ t) :
    (instrumentMeasurement G H 𝒮 copy hcopy).Comparison (gibbsOf H) (heis H.energy (energy_isHermitian H) t)
      (compBall b a E₀ T₁ M s N₀ T r * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2)) := by
  have hb : 0 ≤ b := Restoration.strength_nonneg H
  choose x D hD using exists_termParts H G (c := c₁) hterm
  choose Dj hDj using hjump
  have hK := energyTerms_ball G H 𝒮 copy hcopy hpos hT hπ hBC x D hD
  have hA := jumpParts_ball G H 𝒮 copy hcopy hpos hT hπ hBC Dj hDj
  have hR := blankParts_ball G H 𝒮 copy hcopy hT hN hπ h1 hBC
  have hc := comparison_of_local (fullCircuit_mem_unitary G H 𝒮 copy) (readsOff_instrument G H 𝒮 copy hcopy)
    (fun k => BiasBound.pauliAt_isHermitian k) (fun k => BiasBound.pauliAt_mul_self k) hK hA
    (fun j => levelWeight_nonneg G c₂ j) (fun j => by positivity) hR
    (by linarith [Real.log_pos one_lt_two]) ht
  refine hc.mono ?_
  obtain ⟨hFl, hE, hκ⟩ := card_bounds (Fl := Fl) copy hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  rw [hκ]
  exact final_le hn1 ht hFl (Nat.cast_nonneg _) hE
    (Finset.sum_nonneg fun j _ => mul_nonneg (levelWeight_nonneg G c₁ j) (by positivity))
    (termLevels_ball G hM hs T r hb ha hc₁ hd₁)
    (Finset.sum_nonneg fun j _ => mul_nonneg (levelWeight_nonneg G c₂ j) (Real.sqrt_nonneg _))
    (jumpLevels_ball G hM hs T r ha hE₀ hc₂ hd₂) (blankBall_nonneg a E₀ N₀ T r) (Nat.cast_nonneg _)
    (by linarith [Real.log_pos one_lt_two])

end Core

end InstrumentComparisonSized

open InstrumentComparisonSized

/-- **The constant of Proposition 1 for a local instrument with Lemma 6 for balls.** The coefficient of
Lemma 6 is `a (1 + b)` and its additive constant is `E₀`, the single differences are at most `T₁`, the cells
have size at most `s`, there are at most `N₀` registers at a site and at most `T` rounds of steps of range
`r`. -/
def sizedConst (b a T₁ E₀ : ℝ) (s N₀ T r : ℕ) : ℝ :=
  1 + N₀ + (T₁ + Real.log 2) * N₀ + compBall b (a * (1 + b)) E₀ T₁ 10000 s N₀ T r

theorem one_le_sizedConst (b a T₁ E₀ : ℝ) (s N₀ T r : ℕ) (hT₁ : 0 ≤ T₁) :
    1 ≤ sizedConst b a T₁ E₀ s N₀ T r := by
  have h1 := compBall_nonneg b (a * (1 + b)) E₀ T₁ 10000 s N₀ T r hT₁
  have h2 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have h3 : 0 ≤ T₁ + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  unfold sizedConst
  nlinarith

/-- **Proposition 1 for a local instrument with Lemma 6 for balls.** If a change of one label changes the
log weight by at most `T₁` and Lemma 6 holds for balls with the coefficient `a (1 + b)` and the constant
`E₀`, then the measurement has at most `Λ' n` labels, weights at least `e^{-Λ' n}`, and satisfies the
comparison (16) with `A_t = Λ' n² (1 + t) log (2 n)`, `n = L²`, where `Λ' = sizedConst b a T₁ E₀ s N₀ T r`.
The constant `C₀` depends only on the range and on `a`. -/
theorem exists_instrument_comparison_ball.{u} (R : ℕ) {a : ℝ} (ha : 0 ≤ a) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L : ℕ} [NeZero L] {b T₁ E₀ : ℝ} {s N₀ T r : ℕ} (H : Interaction L 2 R b) (G : Scales L R),
      G.M = 10000 → G.s ≤ s → C₀ * (1 + b) ≤ Real.log G.s → 0 ≤ E₀ → 0 ≤ T₁ →
      ∀ {W : Type u} [Fintype W] [DecidableEq W] {pos : W → Site L} {Fl : Finset W} {κ : ℝ}
      (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
      (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank), (∀ x, pos (copy x) = x) →
      𝒮.rounds.length ≤ T → (∀ x, #{w | pos w = x} ≤ N₀) → (∀ z, 0 < 𝒮.weight (inputMat G H copy) z) →
      (∀ i z c, |Real.log (𝒮.weight (inputMat G H copy) (Function.update z i c)) -
        Real.log (𝒮.weight (inputMat G H copy) z)| ≤ T₁) →
      BoundaryCost (fun i : Fl => pos i) (𝒮.weight (inputMat G H copy)) (a * (1 + b)) E₀ →
        (#Fl : ℝ) ≤ sizedConst b a T₁ E₀ s N₀ T r * (L : ℝ) ^ 2 ∧
        (∀ z, Real.exp (-(sizedConst b a T₁ E₀ s N₀ T r * (L : ℝ) ^ 2)) ≤
          (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) z) ∧
        ∀ t : ℝ, 0 ≤ t → (instrumentMeasurement G H 𝒮 copy hcopy).Comparison (gibbsOf H)
          (heis H.energy (energy_isHermitian H) t)
          (sizedConst b a T₁ E₀ s N₀ T r * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hterm⟩ := exists_localizedTerm R 10000
  obtain ⟨C₂, c₂, hC₂, hc₂, hjump⟩ := exists_localizedJump_pauliAt R 10000
  refine ⟨max (max C₁ C₂) (max ((a + 9) / c₁) ((a + 9) / c₂)),
    le_max_of_le_left (le_max_of_le_left hC₁), ?_⟩
  intro L _ b T₁ E₀ s N₀ T r H G hM hs hlog hE₀ hT₁ W _ _ pos Fl κ 𝒮 copy hcopy hpos hT hN hπ h1 hBC
  have hb : 0 ≤ b := Restoration.strength_nonneg H
  have hb1 : 1 ≤ 1 + b := by linarith
  have hlogC : ∀ C, C ≤ max (max C₁ C₂) (max ((a + 9) / c₁) ((a + 9) / c₂)) → C * (1 + b) ≤ Real.log G.s :=
    fun C hC => (mul_le_mul_of_nonneg_right hC (by linarith)).trans hlog
  have hlog₁ := hlogC C₁ (le_max_of_le_left (le_max_left _ _))
  have hlog₂ := hlogC C₂ (le_max_of_le_left (le_max_right _ _))
  have hdec : ∀ c : ℝ, 0 < c → (a + 9) / c * (1 + b) ≤ Real.log G.s → a * (1 + b) + 9 ≤ c * Real.log G.s :=
    fun c hc h => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
      nlinarith
  have hd₁ := hdec c₁ hc₁ (hlogC _ (le_max_of_le_right (le_max_left _ _)))
  have hd₂ := hdec c₂ hc₂ (hlogC _ (le_max_of_le_right (le_max_right _ _)))
  have hlaw : (instrumentMeasurement G H 𝒮 copy hcopy).law (gibbsOf H) = 𝒮.weight (inputMat G H copy) :=
    funext (law_instrumentMeasurement G H 𝒮 copy hcopy)
  rw [← hlaw] at hπ h1 hBC
  obtain ⟨hFl, -, -⟩ := card_bounds (Fl := Fl) copy hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hn0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hcomp := compBall_nonneg b (a * (1 + b)) E₀ T₁ 10000 s N₀ T r hT₁
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
  have hΛ₀ : 0 ≤ T₁ + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  refine ⟨?_, fun z => ?_, fun t ht => ?_⟩
  · rw [← Fintype.card_coe Fl]
    refine hFl.trans (mul_le_mul_of_nonneg_right ?_ hn0)
    unfold sizedConst
    nlinarith
  · have h2 := exp_le_weight_of_single hπ h1 ((instrumentMeasurement G H 𝒮 copy hcopy).sum_law (gibbsOf H)) z
    refine le_trans (Real.exp_le_exp.mpr ?_) h2
    have h3 : (T₁ + Real.log 2) * Fintype.card Fl ≤ (T₁ + Real.log 2) * (N₀ * (L : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hFl hΛ₀
    have h4 : (T₁ + Real.log 2) * (N₀ * (L : ℝ) ^ 2) ≤ sizedConst b a T₁ E₀ s N₀ T r * (L : ℝ) ^ 2 := by
      unfold sizedConst
      nlinarith
    linarith
  · refine (comparison_of_parts_ball G H 𝒮 copy hcopy (by positivity) hE₀ hT₁ hM hs hpos hT hN hπ h1 hBC
      (hterm H G hM hlog₁) (hjump H G hM hlog₂) hc₁ hc₂ hd₁ hd₂ ht).mono ?_
    have hl : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by linarith)) hl
    unfold sizedConst
    nlinarith

namespace InstrumentComparisonSized

/-- The numbers of `sizedConst`, with bounds by the power `e` of the pitch `m`. -/
structure SizedNumbers (e : ℕ) where
  m : ℕ
  b : ℝ
  T₁ : ℝ
  E₀ : ℝ
  s : ℕ
  N₀ : ℕ
  T : ℕ
  r : ℕ
  two_le : 2 ≤ m
  b_nonneg : 0 ≤ b
  b_le : b ≤ (m : ℝ) ^ e
  T₁_nonneg : 0 ≤ T₁
  T₁_le : T₁ ≤ (m : ℝ) ^ e
  E₀_nonneg : 0 ≤ E₀
  E₀_le : E₀ ≤ (m : ℝ) ^ e
  s_le : s ≤ m ^ e
  N₀_le : N₀ ≤ m ^ e
  T_le : T ≤ m ^ e
  r_le : r ≤ m ^ e

section Size
variable {e : ℕ}

theorem two_le_m : ∀ i : SizedNumbers e, 2 ≤ i.m := fun i => i.two_le

theorem natPower {f : SizedNumbers e → ℕ} (h : ∀ i, f i ≤ i.m ^ e) :
    PowerLE (fun i : SizedNumbers e => i.m) fun i => (f i : ℝ) :=
  ⟨e, fun i => by show (f i : ℝ) ≤ (i.m : ℝ) ^ e; exact_mod_cast h i⟩

/-- The size of the constant `sizedConst` is a double exponential of a power of `m`. -/
theorem expPowerLE_sizedConst {a : ℝ} (ha : 0 ≤ a) :
    ExpPowerLE (fun i : SizedNumbers e => i.m)
      fun i => sizedConst i.b a i.T₁ i.E₀ i.s i.N₀ i.T i.r := by
  have hm := two_le_m (e := e)
  -- the atoms
  have pb : PowerLE (fun i : SizedNumbers e => i.m) fun i => i.b := ⟨e, fun i => i.b_le⟩
  have pT₁ : PowerLE (fun i : SizedNumbers e => i.m) fun i => i.T₁ := ⟨e, fun i => i.T₁_le⟩
  have pE₀ : PowerLE (fun i : SizedNumbers e => i.m) fun i => i.E₀ := ⟨e, fun i => i.E₀_le⟩
  have ps := natPower (fun i : SizedNumbers e => i.s_le)
  have pN₀ := natPower (fun i : SizedNumbers e => i.N₀_le)
  have pT := natPower (fun i : SizedNumbers e => i.T_le)
  have pr := natPower (fun i : SizedNumbers e => i.r_le)
  have pu : PowerLE (fun i : SizedNumbers e => i.m) fun i => ((i.T * i.r : ℕ) : ℝ) :=
    (pT.mul pr (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)).mono fun i => by push_cast; rfl
  have hu0 : ∀ i : SizedNumbers e, (0 : ℝ) ≤ ((i.T * i.r : ℕ) : ℝ) := fun _ => Nat.cast_nonneg _
  -- the coefficient `a (1 + b)`
  have pa : PowerLE (fun i : SizedNumbers e => i.m) fun i => a * (1 + i.b) :=
    PowerLE.const_mul hm a ((PowerLE.const hm 1).add hm pb) fun i => by linarith [i.b_nonneg]
  have ha0 : ∀ i : SizedNumbers e, 0 ≤ a * (1 + i.b) := fun i => mul_nonneg ha (by linarith [i.b_nonneg])
  have pa8 : PowerLE (fun i : SizedNumbers e => i.m) fun i => a * (1 + i.b) + 8 :=
    pa.add hm (PowerLE.const hm 8)
  have ha8 : ∀ i : SizedNumbers e, 0 ≤ a * (1 + i.b) + 8 := fun i => by linarith [ha0 i]
  -- the cone and the level zero
  have hcone : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i => coneBall (a * (1 + i.b)) i.E₀ i.T i.r :=
    ExpPowerLE.exp (((pa8.mul pu ha8 hu0).add hm pE₀).add hm (PowerLE.const hm 1))
  have pz : PowerLE (fun i : SizedNumbers e => i.m) fun i => ((2600 * (10000 * i.s) : ℕ) : ℝ) :=
    (PowerLE.const_mul hm 26000000 ps fun _ => Nat.cast_nonneg _).mono fun i => by push_cast; ring_nf; rfl
  have hzero : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i => zeroBall (a * (1 + i.b)) 10000 i.s :=
    ExpPowerLE.exp (pa8.mul pz ha8 fun _ => Nat.cast_nonneg _)
  have hz1 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i => 8 * zeroBall (a * (1 + i.b)) 10000 i.s + 1 :=
    ((ExpPowerLE.of_power (PowerLE.const hm 8)).mul hm hzero fun i => (zeroBall_pos _ _ _).le).add hm
      (ExpPowerLE.of_power (PowerLE.const hm 1))
  have hz10 : ∀ i : SizedNumbers e, 0 ≤ 8 * zeroBall (a * (1 + i.b)) 10000 i.s + 1 := fun i => by
    linarith [zeroBall_pos (a * (1 + i.b)) 10000 i.s]
  have hcone2 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      2 * coneBall (a * (1 + i.b)) i.E₀ i.T i.r :=
    (ExpPowerLE.of_power (PowerLE.const hm 2)).mul hm hcone fun i => (coneBall_pos _ _ _ _).le
  have hcone20 : ∀ i : SizedNumbers e, 0 ≤ 2 * coneBall (a * (1 + i.b)) i.E₀ i.T i.r := fun i => by
    linarith [coneBall_pos (a * (1 + i.b)) i.E₀ i.T i.r]
  -- the three constants
  have hterm : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      termBall i.b (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r := by
    have h1 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i => max i.b 0 :=
      ExpPowerLE.of_power (pb.mono fun i => (max_eq_left i.b_nonneg).le)
    exact ((h1.mul hm hcone2 hcone20).mul hm hz1 hz10).mono fun i => le_rfl
  have hjump : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      jumpBall (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r :=
    (((ExpPowerLE.of_power (PowerLE.const hm 3)).mul hm hcone2 hcone20).mul hm hz1 hz10).mono fun i => le_rfl
  have p4u : PowerLE (fun i : SizedNumbers e => i.m) fun i => 2 * ((4 * (i.T * i.r) : ℕ) : ℝ) + 1 :=
    ((PowerLE.const_mul hm 8 pu hu0).add hm (PowerLE.const hm 1)).mono fun i => by push_cast; ring_nf; rfl
  have hblank : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r := by
    have h1 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
        (i.N₀ : ℝ) * (2 * ((4 * (i.T * i.r) : ℕ) : ℝ) + 1) ^ 2 :=
      ExpPowerLE.of_power (pN₀.mul (p4u.pow (fun _ => by positivity) 2) (fun _ => Nat.cast_nonneg _)
        fun _ => by positivity)
    have h2 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
        Real.exp (a * (1 + i.b) * ((i.T * i.r : ℕ) : ℝ) + i.E₀) :=
      ExpPowerLE.exp ((pa.mul pu ha0 hu0).add hm pE₀)
    exact (h1.mul hm h2 fun _ => (Real.exp_pos _).le).mono fun i => le_rfl
  have hblank0 : ∀ i : SizedNumbers e, 0 ≤ blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r := fun i =>
    blankBall_nonneg _ _ _ _ _
  -- the constant of the comparison
  have pN' : PowerLE (fun i : SizedNumbers e => i.m) fun i => ((i.N₀ * (2 * (i.T * i.r) + 1) ^ 2 : ℕ) : ℝ) :=
    (pN₀.mul ((((PowerLE.const_mul hm 2 pu hu0).add hm (PowerLE.const hm 1))).pow (fun _ => by positivity) 2)
      (fun _ => Nat.cast_nonneg _) fun _ => by positivity).mono fun i => by push_cast; rfl
  have pΛ₀ : PowerLE (fun i : SizedNumbers e => i.m) fun i => i.T₁ + Real.log 2 :=
    pT₁.add hm (PowerLE.const hm _)
  have hΛ₀0 : ∀ i : SizedNumbers e, 0 ≤ i.T₁ + Real.log 2 := fun i => by
    linarith [i.T₁_nonneg, Real.log_pos one_lt_two]
  have plog : PowerLE (fun i : SizedNumbers e => i.m) fun i => Real.log ((i.N₀ : ℝ) + 1) :=
    (pN₀.add hm (PowerLE.const hm 1)).mono fun i => by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i.N₀ : ℝ) + 1 by positivity)
      linarith
  have hlog0 : ∀ i : SizedNumbers e, 0 ≤ Real.log ((i.N₀ : ℝ) + 1) := fun i =>
    Real.log_nonneg (by linarith [(Nat.cast_nonneg i.N₀ : (0 : ℝ) ≤ i.N₀)])
  have pinv : PowerLE (fun i : SizedNumbers e => i.m) fun _ => 1 / Real.log 2 := PowerLE.const hm _
  have hinv0 : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
  have hX : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      4 * termBall i.b (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r +
        (2 * (((i.N₀ * (2 * (i.T * i.r) + 1) ^ 2 : ℕ) : ℝ) * (i.T₁ + Real.log 2)) + 4) *
          blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r +
        2 * blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r * Real.log ((i.N₀ : ℝ) + 1) := by
    have h1 := (ExpPowerLE.of_power (PowerLE.const hm 4)).mul hm hterm fun i => termBall_nonneg _ _ _ _ _ _ _
    have h2 : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
        2 * (((i.N₀ * (2 * (i.T * i.r) + 1) ^ 2 : ℕ) : ℝ) * (i.T₁ + Real.log 2)) + 4 :=
      ExpPowerLE.of_power ((PowerLE.const_mul hm 2 (pN'.mul pΛ₀ (fun _ => Nat.cast_nonneg _) hΛ₀0)
        fun i => mul_nonneg (Nat.cast_nonneg _) (hΛ₀0 i)).add hm (PowerLE.const hm 4))
    have h3 := (ExpPowerLE.of_power (PowerLE.const hm 2)).mul hm hblank hblank0
    have h4 := h3.mul hm (ExpPowerLE.of_power plog) hlog0
    exact (h1.add hm (h2.mul hm hblank hblank0)).add hm h4
  have hcomp : ExpPowerLE (fun i : SizedNumbers e => i.m) fun i =>
      compBall i.b (a * (1 + i.b)) i.E₀ i.T₁ 10000 i.s i.N₀ i.T i.r := by
    have hX0 : ∀ i : SizedNumbers e, 0 ≤ 4 * termBall i.b (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r +
        (2 * (((i.N₀ * (2 * (i.T * i.r) + 1) ^ 2 : ℕ) : ℝ) * (i.T₁ + Real.log 2)) + 4) *
          blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r +
        2 * blankBall (a * (1 + i.b)) i.E₀ i.N₀ i.T i.r * Real.log ((i.N₀ : ℝ) + 1) := fun i => by
      have := termBall_nonneg i.b (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r
      have := hblank0 i
      have := hΛ₀0 i
      have := hlog0 i
      positivity
    have h1 := hX.mul hm (ExpPowerLE.of_power pinv) fun _ => hinv0
    have h2 := (h1.add hm ((ExpPowerLE.of_power (PowerLE.const hm 2)).mul hm hblank hblank0))
    have h3 := (ExpPowerLE.of_power (PowerLE.const hm 12)).mul hm h2 fun i => by
      have := hX0 i
      have := hblank0 i
      positivity
    have hj0 : ∀ i : SizedNumbers e, 0 ≤ jumpBall (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r := fun i =>
      jumpBall_nonneg _ _ _ _ _ _
    have hjj := hjump.mul hm hjump hj0
    have hjj0 : ∀ i : SizedNumbers e, 0 ≤ jumpBall (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r *
        jumpBall (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r := fun i => mul_nonneg (hj0 i) (hj0 i)
    have h4 := ((ExpPowerLE.of_power (PowerLE.const hm 4)).mul hm hjj hjj0).mul hm
      (ExpPowerLE.of_power pinv) fun _ => hinv0
    have h5 := (ExpPowerLE.of_power pN₀).mul hm (h3.add hm h4) fun i => by
      have := hX0 i
      have := hblank0 i
      have := jumpBall_nonneg (a * (1 + i.b)) i.E₀ 10000 i.s i.T i.r
      positivity
    refine h5.mono fun i => le_of_eq ?_
    unfold compBall
    ring
  refine ((((ExpPowerLE.of_power (PowerLE.const hm 1)).add hm (ExpPowerLE.of_power pN₀)).add hm
    (ExpPowerLE.of_power (pΛ₀.mul pN₀ hΛ₀0 fun _ => Nat.cast_nonneg _))).add hm hcomp).mono fun i => le_rfl

end Size

end InstrumentComparisonSized

/-- **The size of the constant of Proposition 1**: if all numbers are at most the power `e` of the pitch
`m ≥ 2`, then `1 ≤ sizedConst … ≤ exp (m^e')`, with an exponent `e'` that depends only on `a` and `e`. -/
theorem sizedConst_le {a : ℝ} (ha : 0 ≤ a) (e : ℕ) : ∃ e' : ℕ, ∀ (m : ℕ) (b T₁ E₀ : ℝ) (s N₀ T r : ℕ),
    2 ≤ m → 0 ≤ b → b ≤ (m : ℝ) ^ e → 0 ≤ T₁ → T₁ ≤ (m : ℝ) ^ e → 0 ≤ E₀ → E₀ ≤ (m : ℝ) ^ e → s ≤ m ^ e →
      N₀ ≤ m ^ e → T ≤ m ^ e → r ≤ m ^ e →
        1 ≤ sizedConst b a T₁ E₀ s N₀ T r ∧ sizedConst b a T₁ E₀ s N₀ T r ≤ Real.exp ((m : ℝ) ^ e') := by
  obtain ⟨e', he'⟩ := expPowerLE_sizedConst (e := e) ha
  refine ⟨e', fun m b T₁ E₀ s N₀ T r hm hb0 hb hT₁0 hT₁ hE₀0 hE₀ hs hN₀ hT hr =>
    ⟨one_le_sizedConst b a T₁ E₀ s N₀ T r hT₁0, ?_⟩⟩
  exact he' ⟨m, b, T₁, E₀, s, N₀, T, r, hm, hb0, hb, hT₁0, hT₁, hE₀0, hE₀, hs, hN₀, hT, hr⟩

namespace InstrumentComparisonSized

/-- The conditions with smaller constants are weaker (a copy of `MeasurementNumbers.Small.mono` of
LocalAnalysisProof.lean, to keep the imports small). -/
theorem small_mono {𝒩 : MeasurementNumbers} {b : ℝ} {Q Q' g g' : ℕ} {C C' c c' : ℝ}
    (h : 𝒩.Small b Q g C c) (hb : 0 ≤ b) (hQ : Q' ≤ Q) (hg : g' ≤ g) (hC : C' ≤ C) (hc : c ≤ c') :
    𝒩.Small b Q' g' C' c' where
  s_large := (mul_le_mul_of_nonneg_right hC (by linarith)).trans h.s_large
  one_le_ρ := h.one_le_ρ
  passes := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.η_pos; positivity) h.passes
  tail := by
    refine ParameterChoice.mul_le_one hQ hg h.one_le_ρ (Real.exp_pos _).le (le_trans ?_ h.tail)
    have h1 : 0 ≤ (𝒩.s : ℝ) * Real.log 𝒩.s := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    gcongr
  boxes₁ := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.ζ₁_pos; positivity) h.boxes₁
  boxes₂ := ParameterChoice.mul_le_one hQ hg h.one_le_ρ (by have := h.ζ₂_pos; positivity) h.boxes₂
  κ_pos := h.κ_pos
  κ_le := h.κ_le
  η_pos := h.η_pos
  ζ₁_pos := h.ζ₁_pos
  ζ₂_pos := h.ζ₂_pos

/-- The numbers of the steps of the measurement are at most `m^(2e + 14)`. -/
theorem step_numbers_le {𝒩 : MeasurementNumbers} {e : ℕ} (h : 𝒩.Sized e) :
    stepRounds 𝒩.D₁ 𝒩.D₂ ≤ 𝒩.m ^ (2 * e + 14) ∧ 𝒩.radius ≤ 𝒩.m ^ (2 * e + 14) ∧
      5 * 𝒩.k + 3 ≤ 𝒩.m ^ (2 * e + 14) ∧ 𝒩.s ≤ 𝒩.m ^ (2 * e + 14) := by
  have hm := h.two_le
  obtain ⟨X, hX⟩ : ∃ X, X = 𝒩.m ^ e := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 𝒩.m ^ 13 := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := hX ▸ Nat.one_le_pow _ _ (by omega)
  have hD : 𝒩.s + 𝒩.D₁ + 𝒩.D₂ ≤ X := by have := h.lengths_le; omega
  have hk : 𝒩.k ≤ X := hX ▸ h.k_le
  have h13 : 8192 ≤ Y := by
    rw [hY]
    calc (8192 : ℕ) = 2 ^ 13 := by norm_num
      _ ≤ 𝒩.m ^ 13 := Nat.pow_le_pow_left hm 13
  have e1 : 𝒩.m ^ (2 * e + 14) = X * X * (𝒩.m * Y) := by
    rw [hX, hY, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    ring
  have hXX : X ≤ X * X := Nat.le_mul_of_pos_left X hX1
  have hmm : 16384 ≤ 𝒩.m * Y := by nlinarith
  rw [e1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stepRounds, stepColors, stepReach]
    obtain ⟨A, hA⟩ : ∃ A, A = 2 * (2 * (2 * 𝒩.D₁ + 2 * 𝒩.D₂ + 3)) + 1 := ⟨_, rfl⟩
    rw [← hA]
    have hin : A ≤ 21 * X := by omega
    have hsq : A ^ 2 ≤ 441 * (X * X) := by
      calc A ^ 2 ≤ (21 * X) ^ 2 := Nat.pow_le_pow_left hin 2
        _ = 441 * (X * X) := by ring
    have hXX1 : 1 ≤ X * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 4 * (5 * A ^ 2 + 1) ≤ 16384 * (X * X) := by omega
      _ = X * X * 16384 := by ring
      _ ≤ X * X * (𝒩.m * Y) := Nat.mul_le_mul_left _ hmm
  · rw [MeasurementNumbers.radius, stepRadius, stepReach]
    have hin : 2 * (2 * 𝒩.D₁ + 2 * 𝒩.D₂ + 3) + 3 ≤ 13 * X := by omega
    have h52 : 4 * 13 * 𝒩.m ≤ 𝒩.m * Y := by nlinarith
    calc (2 * (2 * 𝒩.D₁ + 2 * 𝒩.D₂ + 3) + 3) * (4 * 𝒩.m) ≤ 13 * X * (4 * 𝒩.m) := Nat.mul_le_mul_right _ hin
      _ = X * (4 * 13 * 𝒩.m) := by ring
      _ ≤ X * X * (𝒩.m * Y) := Nat.mul_le_mul hXX h52
  · calc 5 * 𝒩.k + 3 ≤ X * 16384 := by omega
      _ ≤ X * X * (𝒩.m * Y) := Nat.mul_le_mul hXX hmm
  · calc 𝒩.s ≤ X * 1 := by omega
      _ ≤ X * X * (𝒩.m * Y) := Nat.mul_le_mul hXX (by omega)

/-- The strength is at most the cell size if `C (1 + b) ≤ log s` with `1 ≤ C`. -/
theorem strength_le {s : ℕ} {b C : ℝ} (hb : 0 ≤ b) (hC : 1 ≤ C) (h : C * (1 + b) ≤ Real.log s) : b ≤ s := by
  have h1 : Real.log s ≤ s := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      simp
    · have := Real.add_one_le_exp (Real.log s)
      rw [Real.exp_log (by exact_mod_cast hs)] at this
      linarith
  nlinarith

theorem exp_neg_pow_le {m : ℕ} (hm : 1 ≤ m) {e e' : ℕ} (h : e ≤ e') :
    Real.exp (-(m : ℝ) ^ e') ≤ Real.exp (-(m : ℝ) ^ e) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  exact pow_le_pow_right₀ (by exact_mod_cast hm) h

end InstrumentComparisonSized

open InstrumentComparisonSized

/-- **The measurement is good, with explicit sizes**: `exists_good` with `ε₀ ≥ e^{-m^e'}` and
`Λ ≤ e^{m^e'}` if the numbers of the measurement are powers `≤ m^e` of the pitch. The hypothesis is the
statement of `exists_boundaryCost` (Lemma 6 for balls, with the coefficient `a (1 + b)`). -/
theorem exists_good_sized_of_boundaryCost (R c₁ c₂ : ℕ)
    (hBC : ∃ (Q : ℕ) (C c a : ℝ), 1 ≤ Q ∧ 0 < c ∧ 0 ≤ a ∧ ∀ e : ℕ, ∃ e' : ℕ,
      ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C c → 𝒩.Sized e →
        ∃ ε₀ : ℝ, Real.exp (-(𝒩.m : ℝ) ^ e') ≤ ε₀ ∧ ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L)
          (H₀ H H' : Interaction L 2 R b), (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
            BoundaryCost (fun i : flags L S.n 𝒩.k => S.pos H₀ i)
              ((S.instrument H₀ H').weight (inputMat S.G H (wireCopy L S.n 𝒩.k))) (a * (1 + b))
                ((𝒩.m : ℝ) ^ e')) :
    ∃ (Q : ℕ) (C c : ℝ), 1 ≤ Q ∧ 0 < c ∧ ∀ e : ℕ, ∃ e' : ℕ,
      ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C c → 𝒩.Sized e →
        ∃ ε₀ Λ : ℝ, Real.exp (-(𝒩.m : ℝ) ^ e') ≤ ε₀ ∧ 1 ≤ Λ ∧ Λ ≤ Real.exp ((𝒩.m : ℝ) ^ e') ∧
          ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L) (H₀ H H' : Interaction L 2 R b),
            (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
              (#(flags L S.n 𝒩.k) : ℝ) ≤ Λ * (L : ℝ) ^ 2 ∧ GoodMeasurement H Λ (S.measurement H₀ H H') ∧
                ∀ z, Decays ((S.measurement H₀ H H').branch (gibbsOf H) z) (Q * 𝒩.ρ ^ 9 : ℕ) := by
  obtain ⟨Q₂, C₂, c₂', a, hQ₂, hc₂', ha, hBC⟩ := hBC
  obtain ⟨Q₁, j, C₁, c₁', hQ₁, hC₁, hc₁', hclus⟩ := exists_branch_clusters_sized R c₁ c₂
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_instrument_comparison_ball.{0} R ha
  refine ⟨max Q₁ Q₂, max C₁ (max C₂ C₃), min c₁' c₂', le_max_of_le_left hQ₁, lt_min hc₁' hc₂', fun e => ?_⟩
  obtain ⟨e₂, he₂⟩ := hBC e
  obtain ⟨e₃, he₃⟩ := sizedConst_le ha (max (14 * e + 103) e₂)
  refine ⟨max e₃ (max (e * j) e₂), fun 𝒩 b hb ec₁ ec₂ h𝒩 hS => ?_⟩
  subst ec₁ ec₂
  have hm := hS.two_le
  have hm1 : 1 ≤ 𝒩.m := by omega
  have hb1 : 0 ≤ 1 + b := by linarith
  have h₁ : 𝒩.Small b Q₁ 9 C₁ c₁' :=
    small_mono h𝒩 hb (le_max_left _ _) le_rfl (le_max_left _ _) (min_le_left _ _)
  have h₂ : 𝒩.Small b Q₂ 9 C₂ c₂' :=
    small_mono h𝒩 hb (le_max_right _ _) le_rfl (le_max_of_le_right (le_max_left _ _)) (min_le_right _ _)
  have hs₃ : C₃ * (1 + b) ≤ Real.log 𝒩.s :=
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hb1).trans h𝒩.s_large
  obtain ⟨ε₁, hε₁, hclus⟩ := hclus 𝒩.s b h₁.s_large
  obtain ⟨ε₂, hε₂, hBC⟩ := he₂ 𝒩 b hb rfl rfl h₂ hS
  -- the numbers of `sizedConst`
  obtain ⟨hTn, hrn, hNn, hsn⟩ := step_numbers_le hS
  have hκ' : Real.exp (-(𝒩.m : ℝ) ^ (2 * e + 14)) ≤ 𝒩.κ :=
    (exp_neg_pow_le hm1 (by omega)).trans hS.κ_ge
  have hT₁ := influenceT_le hm hκ' h𝒩.κ_le hTn hrn hNn
  have hT₁0 : 0 ≤ influenceT 𝒩.κ (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius := by
    rw [influenceT]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ h𝒩.κ_pos).mpr h𝒩.κ_le))
  have hmR : (1 : ℝ) ≤ 𝒩.m := by exact_mod_cast hm1
  have hpow : ∀ {x y : ℕ}, x ≤ y → (𝒩.m : ℝ) ^ x ≤ (𝒩.m : ℝ) ^ y := fun h => pow_le_pow_right₀ hmR h
  have hnat : ∀ {n x : ℕ}, n ≤ 𝒩.m ^ x → x ≤ max (14 * e + 103) e₂ → n ≤ 𝒩.m ^ max (14 * e + 103) e₂ :=
    fun h hx => h.trans (Nat.pow_le_pow_right (by omega) hx)
  have h103 : ∀ {x : ℕ}, x ≤ 14 * e + 103 → x ≤ max (14 * e + 103) e₂ := fun h => le_max_of_le_left h
  have hbm : b ≤ (𝒩.m : ℝ) ^ max (14 * e + 103) e₂ := by
    have h1 := strength_le hb (le_max_of_le_left hC₁) h𝒩.s_large
    have h2 : (𝒩.s : ℝ) ≤ (𝒩.m : ℝ) ^ (2 * e + 14) := by exact_mod_cast hsn
    exact h1.trans (h2.trans (hpow (h103 (by omega))))
  obtain ⟨hΛ1, hΛ⟩ := he₃ 𝒩.m b (influenceT 𝒩.κ (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius)
    ((𝒩.m : ℝ) ^ e₂) 𝒩.s (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius hm hb hbm hT₁0
    (hT₁.trans (hpow (h103 (by omega)))) (by positivity) (hpow (le_max_right _ _))
    (hnat hsn (h103 (by omega))) (hnat hNn (h103 (by omega))) (hnat hTn (h103 (by omega)))
    (hnat hrn (h103 (by omega)))
  refine ⟨min ε₁ ε₂, sizedConst b a (influenceT 𝒩.κ (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius)
    ((𝒩.m : ℝ) ^ e₂) 𝒩.s (5 * 𝒩.k + 3) (stepRounds 𝒩.D₁ 𝒩.D₂) 𝒩.radius, le_min ?_ ?_, hΛ1,
    hΛ.trans (Real.exp_le_exp.mpr (hpow (le_max_left _ _))), ?_⟩
  · refine le_trans ?_ hε₁
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 : (𝒩.s : ℝ) ≤ (𝒩.m : ℝ) ^ e := by
      have := hS.lengths_le
      exact_mod_cast (by omega : 𝒩.s ≤ 𝒩.m ^ e)
    calc (𝒩.s : ℝ) ^ j ≤ ((𝒩.m : ℝ) ^ e) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 j
      _ = (𝒩.m : ℝ) ^ (e * j) := (pow_mul _ _ _).symm
      _ ≤ _ := hpow (le_max_of_le_right (le_max_left _ _))
  · exact (exp_neg_pow_le hm1 (le_max_of_le_right (le_max_right _ _))).trans hε₂
  intro L _ S H₀ H H' hH
  have hH₁ : ∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₁ := fun Z => (hH Z).trans (min_le_left _ _)
  have hH₂ : ∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₂ := fun Z => (hH Z).trans (min_le_right _ _)
  have hρ1 := h𝒩.one_le_ρ
  -- the decay in the branches
  have hpat : ∀ {X₀ : Finset (Site L)} (hX₀ : #X₀ ≤ 2) (y : Step S.n → Fin 𝒩.k → Fin 2),
      Clusters (Prod.fst : Reg L → Site L) (Q₁ * 𝒩.ρ ^ 9 : ℕ)
        (branchMatrix S.G H (S.pattern H₀ H' hX₀ y).operations)ᴴ ∧
      Clusters (id : Site L → Site L) (Q₁ * 𝒩.ρ ^ 9 : ℕ)
        (branchMatrix S.G H (S.pattern H₀ H' hX₀ y).operations) := fun hX₀ y =>
    hclus H H' S.G le_rfl le_rfl S.scale_M S.scale_s hH₁ (S.pattern H₀ H' hX₀ y)
      (S.pattern H₀ H' hX₀ y).operations (by rw [(S.pattern H₀ H' hX₀ y).matrix_eq, S.amp])
      (S.F.P H').diam_region₁ ((S.F.P H').diam_region₂ _ _) hρ1
      h₁.passes (by have h := h₁.boxes₁; rw [← S.hζ₁] at h; exact h)
      (by have h := h₁.boxes₂; rw [← S.hζ₂] at h; exact h) h₁.tail
  -- the weights of the labels
  have hM := blankProj_mul_inputMat S.G H _ _ (S.copy_notMem_blank H₀ H')
  have hM0 := inputMat_ne_zero S.G H (wireCopy L S.n 𝒩.k)
  have hπ := (S.instrument H₀ H').weight_pos h𝒩.κ_pos hM hM0
  have hsingle := Instrument.abs_log_weight_update_le (S.instrument H₀ H') h𝒩.κ_pos h𝒩.κ_le
    (S.length_rounds H₀ H').le (S.card_pos_le H₀) hM hM0
  obtain ⟨hd, hlaw, hcmp⟩ := hcomp H S.G S.scale_M S.scale_s.le (by rw [S.scale_s]; exact hs₃)
    (by positivity) hT₁0 (S.instrument H₀ H') (wireCopy L S.n 𝒩.k) (S.copy_notMem_blank H₀ H') (fun _ => rfl)
    (S.length_rounds H₀ H').le (S.card_pos_le H₀) hπ hsingle (hBC S H₀ H H' hH₂)
  refine ⟨hd, ⟨fun z => hlaw _, fun t ht => (hcmp t ht).relabel _ _ _⟩, fun z => ?_⟩
  have hQρ : 0 < Q₁ * 𝒩.ρ ^ 9 := Nat.mul_pos hQ₁ (Nat.pow_pos hρ1)
  refine Decays.mono ((S.hasOperations H₀ H' (X₀ := ∅) (by simp) _).decays_relabel S.G H _
    (S.copy_notMem_blank H₀ H') (Nat.cast_nonneg _) (hpat (X₀ := ∅) (by simp) _).2) (by exact_mod_cast hQρ) ?_
  exact_mod_cast Nat.mul_le_mul_right _ (le_max_left Q₁ Q₂)

/-- **Proposition 1 for a local instrument, with explicit sizes.** With Lemma 6 for balls in the form
`BoundaryCost` with the coefficient `a (1 + b)`, the measurement is good with a constant `Λ' ≤ e^{m^e'}` if
all given numbers are at most `m^e` and `log s ≥ C₀ (1 + b)`. Here `C₀` depends only on `R` and `a`, and `e'`
only on `a` and `e`. -/
theorem exists_instrument_comparison_sized.{u} (R : ℕ) {a : ℝ} (ha : 0 ≤ a) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ e : ℕ, ∃ e' : ℕ, ∀ (m : ℕ) (b T₁ E₀ : ℝ) (s N₀ T r : ℕ), 2 ≤ m → 0 ≤ b → b ≤ (m : ℝ) ^ e → 0 ≤ T₁ →
      T₁ ≤ (m : ℝ) ^ e → 0 ≤ E₀ → E₀ ≤ (m : ℝ) ^ e → s ≤ m ^ e → N₀ ≤ m ^ e → T ≤ m ^ e → r ≤ m ^ e →
      ∃ Λ' : ℝ, 1 ≤ Λ' ∧ Λ' ≤ Real.exp ((m : ℝ) ^ e') ∧
        ∀ {L : ℕ} [NeZero L] (H : Interaction L 2 R b) (G : Scales L R), G.M = 10000 → G.s ≤ s →
        C₀ * (1 + b) ≤ Real.log G.s → ∀ {W : Type u} [Fintype W] [DecidableEq W] {pos : W → Site L}
        {Fl : Finset W} {κ : ℝ} (𝒮 : Instrument W 2 pos Fl κ r) (copy : Site L ↪ W)
        (hcopy : ∀ p ∈ 𝒮.rounds.flatten, ∀ x, copy x ∉ p.blank), (∀ x, pos (copy x) = x) →
        𝒮.rounds.length ≤ T → (∀ x, #{w | pos w = x} ≤ N₀) → (∀ z, 0 < 𝒮.weight (inputMat G H copy) z) →
        (∀ i z c, |Real.log (𝒮.weight (inputMat G H copy) (Function.update z i c)) -
          Real.log (𝒮.weight (inputMat G H copy) z)| ≤ T₁) →
        BoundaryCost (fun i : Fl => pos i) (𝒮.weight (inputMat G H copy)) (a * (1 + b)) E₀ →
          (#Fl : ℝ) ≤ Λ' * (L : ℝ) ^ 2 ∧
            GoodMeasurement H Λ' ((instrumentMeasurement G H 𝒮 copy hcopy).relabel Fl.equivFin) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_instrument_comparison_ball.{u} R ha
  refine ⟨C₀, hC₀, fun e => ?_⟩
  obtain ⟨e', he'⟩ := sizedConst_le ha e
  refine ⟨e', fun m b T₁ E₀ s N₀ T r hm hb0 hb hT₁0 hT₁ hE₀0 hE₀ hs hN₀ hT hr => ?_⟩
  obtain ⟨h1, h2⟩ := he' m b T₁ E₀ s N₀ T r hm hb0 hb hT₁0 hT₁ hE₀0 hE₀ hs hN₀ hT hr
  refine ⟨sizedConst b a T₁ E₀ s N₀ T r, h1, h2, ?_⟩
  intro L _ H G hM hGs hlog W _ _ pos Fl κ 𝒮 copy hcopy hpos hTl hN hπ hsingle hBC
  obtain ⟨hd, hlaw, hcmp⟩ := h H G hM hGs hlog hE₀0 hT₁0 𝒮 copy hcopy hpos hTl hN hπ hsingle hBC
  exact ⟨hd, ⟨fun z => hlaw _, fun t ht => (hcmp t ht).relabel _ _ _⟩⟩

/-- **The measurement is good, with explicit sizes**: `exists_good` of PropositionOne.lean with
`ε₀ ≥ e^{-m^e'}` and `1 ≤ Λ ≤ e^{m^e'}` if the numbers of the measurement are powers `≤ m^e` of the pitch
`m`. -/
theorem exists_good_sized (R c₁ c₂ : ℕ) : ∃ (Q : ℕ) (C c : ℝ), 1 ≤ Q ∧ 0 < c ∧ ∀ e : ℕ, ∃ e' : ℕ,
    ∀ (𝒩 : MeasurementNumbers) (b : ℝ), 0 ≤ b → 𝒩.c₁ = c₁ → 𝒩.c₂ = c₂ → 𝒩.Small b Q 9 C c → 𝒩.Sized e →
      ∃ ε₀ Λ : ℝ, Real.exp (-(𝒩.m : ℝ) ^ e') ≤ ε₀ ∧ 1 ≤ Λ ∧ Λ ≤ Real.exp ((𝒩.m : ℝ) ^ e') ∧
        ∀ {L : ℕ} [NeZero L] (S : MeasurementSetup 𝒩 R b L) (H₀ H H' : Interaction L 2 R b),
          (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
            (#(flags L S.n 𝒩.k) : ℝ) ≤ Λ * (L : ℝ) ^ 2 ∧ GoodMeasurement H Λ (S.measurement H₀ H H') ∧
              ∀ z, Decays ((S.measurement H₀ H H').branch (gibbsOf H) z) (Q * 𝒩.ρ ^ 9 : ℕ) :=
  exists_good_sized_of_boundaryCost R c₁ c₂ (exists_boundaryCost R c₁ c₂)

end LocalExpectations
