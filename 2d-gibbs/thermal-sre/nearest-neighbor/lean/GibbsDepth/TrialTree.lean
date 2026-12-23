import GibbsDepth.FirstSquare
import GibbsDepth.TwoRings

/-!
# The tree of trials over all main marks (Sections 14.2, 15.2 and 15.4)

At every main mark there is a list of `Nt` trials. The trial `i` at the mark `μ` has a first ring `R₁ μ i`,
and `FirstSquare.lean` describes one trial: up to a small relative error, the partition function is a weighted
sum over finitely many successes, which are openings of the first ring, and one failure. All data are chosen
before the rest of the Hamiltonian, and the successes have at least one third of the weight. This file puts
the trials together. At every mark the trials are made in the order `i = 0, 1, ...` until the first success.

## The abstract tree

The states and the bookkeeping are those of `Trials.lean`: `TrialConfig`, `TrialEstimates`, `trialCoeff`. The
weights `a` of the successes and `f` of the failures do not depend on the function `Z` on the states.

* `treeError M N ε = 2 M ((3/4)^N + N ε)`: the relative error for `M` marks with `N` trials, if one trial has
  the relative error `ε`. The first term is the weight of the exhausted lists, Eq. (390).
* `TrialTree.abs_sum_sub_le`: the expansion over all complete assignments of successes, with this relative
  error.
* `TrialTree.log_ge`: if two functions with the same weights are ordered on all complete assignments, up to
  `η` in the logarithm, then they are ordered at the start, up to `η + 3 treeError M N ε`.
* `TrialTree.treeError_le`: the error is at most `1 / X` if `N ≥ 4 log (4 M X)` and `ε` is small.

## The Hamiltonians of the states

* `RingData.HasTrial`: the hypothesis on one first ring, which is the conclusion of `exists_first_square`.
* `Successes R₁ q cap`: a complete assignment, that is, for every mark the successful trial and an opening of
  its first ring with admissible fields.
* `treeHam H F R₁ D₂ B τ`: the Hamiltonian for the complete assignment `τ`. It has the ordinary terms of `F`
  that are outer terms for all successful first rings and do not meet the disks of the failed trials
  (`KeptTerm`), the operators `B μ i` of the failed trials, and minus the fields of the successful first
  rings.
* `TreeSetting`: the hypotheses on the positions of the first rings. The centers of different first squares
  have distance at least three times the sum of their radii, all terms near a first ring belong to `F`, and
  the far operators act at distance more than `5 r / 2` from the centers.
* `TrialTree.exists_far_operator`: in every state in which a trial is untouched, the Hamiltonian is the sum of
  the ordinary terms near its first ring and of an operator beyond the radius `5 r / 2`. The norm of this
  operator is at most a polynomial in the number of sites, the numbers of marks and trials, and the norms of
  the fields and of the failure operators.

## Main results

* `exists_tree`: there are failure operators, weights and complete assignments such that for ALL far operators
  `X` at once the partition function of `∑ Z ∈ F, H.term Z + X` is the weighted sum of those of `treeHam + X`,
  up to the relative error `treeError`. Consequently the comparison of pressures passes from all `treeHam` to
  the original Hamiltonian, with the loss `3 treeError`.
* `TwoRings.exists_trials`: the same for the two rings of Section 15.4, in the notation of `TwoRings.lean`:
  the comparison passes from all `T.ham τ H B` to the Hamiltonian of the disk `T.S`.
* `exists_two_ring_trials`: this statement with the trials of `exists_first_trial`. There is no open
  hypothesis on a trial, only conditions on the lengths, and the loss is `r^{-a}` for the radius `r` of the
  main ring.
* `PressureComparison.trans`: two comparisons can be combined.

The structure `TwoRings` needs a spacing `g` of the candidates of the main ring that is much smaller than its
half height. So the two statements about `TwoRings` have content only with the condition
`10000 (w + hmax + r₀ + s) ≤ N g` in `RingData.scale_g`. The other statements hold for all first rings.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The abstract tree of trials -/

/-- **The relative error of the tree** for `M` marks with `N` trials each. The first term is the weight of the
exhausted lists, and `ε` is the relative error of one trial. -/
def treeError (M N : ℕ) (ε : ℝ) : ℝ := 2 * (M * ((3 / 4) ^ N + N * ε))

namespace TrialTree

theorem treeError_nonneg (M N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ treeError M N ε := by
  unfold treeError; positivity

/-- **The number of trials.** A multiple of a logarithm suffices for an error below a given bound `1 / X`. -/
theorem treeError_le {M N : ℕ} {ε X : ℝ} (hM : 1 ≤ M) (hX : 1 ≤ X) (hN : 4 * Real.log (4 * M * X) ≤ N)
    (hε : 4 * M * X * (N * ε) ≤ 1) : treeError M N ε ≤ 1 / X := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : 0 < 4 * M * X := by positivity
  have h₁ : (3 / 4 : ℝ) ^ N ≤ 1 / (4 * M * X) := by
    have h₂ : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by linarith [Real.add_one_le_exp (-(1 / 4) : ℝ)]
    calc (3 / 4 : ℝ) ^ N ≤ Real.exp (-(1 / 4)) ^ N := pow_le_pow_left₀ (by norm_num) h₂ _
      _ = Real.exp (-(N / 4)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (4 * M * X)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log h0, one_div]
  have h₂ : N * ε ≤ 1 / (4 * M * X) := by rw [le_div_iff₀ h0]; linarith
  calc treeError M N ε ≤ 2 * (M * (1 / (4 * M * X) + 1 / (4 * M * X))) := by
        unfold treeError
        gcongr
    _ = 1 / X := by field_simp; ring

/-- The numerical conditions of the tree, when all quantities are bounded by powers of the radius `r` of the
main ring. -/
theorem numbers {a K Nt K₁ r₁ nD : ℕ} {r b β ε C : ℝ} (hr : 1000 ≤ r) (hb0 : 0 ≤ b) (hb : b ≤ r)
    (hD : (nD : ℝ) ≤ 100 * r ^ 2) (hK1 : 1 ≤ K) (hK : 4 * (K : ℝ) ≤ 12 * r) (hNt : (Nt : ℝ) ≤ r)
    (hβ0 : 0 ≤ β) (hβ : β ≤ r ^ 2) (hK₁ : 4 * (K₁ : ℝ) ≤ 12 * r) (hr₁ : (r₁ : ℝ) ≤ r)
    (hr₁1 : 1 ≤ r₁) (hC : 12 * (a : ℝ) + 120 ≤ C) (h₁ : (4 * (a : ℝ) + 8) * Real.log r ≤ Nt)
    (h₂ : C * Real.log r ≤ (r₁ : ℝ) ^ (1 / 4 : ℝ)) (hε : ε = Real.exp (-(r₁ : ℝ) ^ (1 / 4 : ℝ))) :
    ε ≤ 1 / 12 ∧ 3 * treeError (4 * K) Nt ε ≤ 1 / r ^ a ∧ 1 / r ^ a ≤ 1 ∧
      2 * (nD * b) + 4 * K * (Nt * β + 4 * K₁ * (r₁ : ℝ) ^ (12 * (a + 9))) + r ^ a ≤ Real.exp r₁ := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hNt0 : (0 : ℝ) ≤ Nt := Nat.cast_nonneg _
  have hr₁1' : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁1
  set x := Real.log r with hx
  have hx0 : 0 ≤ x := Real.log_nonneg hr1
  have hpow : ∀ n : ℕ, r ^ n = Real.exp (n * x) := fun n => by rw [Real.exp_nat_mul, hx, Real.exp_log hr0]
  have hεb : ∀ n : ℕ, (n : ℝ) ≤ C → r ^ n * ε ≤ 1 := fun n hn => by
    rw [hpow, hε, ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have := mul_le_mul_of_nonneg_right hn hx0
    linarith
  have hε0 : 0 < ε := by rw [hε]; exact Real.exp_pos _
  have hpa : 1 ≤ r ^ a := one_le_pow₀ hr1
  -- the number of leaves of the tree
  have hX : 4 * ((4 * K : ℕ) : ℝ) * (3 * r ^ a) ≤ r ^ (a + 2) := by
    push_cast
    calc 4 * (4 * (K : ℝ)) * (3 * r ^ a) ≤ 4 * (12 * r) * (3 * r ^ a) := by gcongr
      _ = 144 * r * r ^ a := by ring
      _ ≤ r * r * r ^ a := by gcongr; linarith
      _ = r ^ (a + 2) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hεb 1 (by push_cast; linarith)
    rw [pow_one] at h
    nlinarith
  · have h := treeError_le (M := 4 * K) (N := Nt) (ε := ε) (X := 3 * r ^ a) (by omega) (by linarith) ?_ ?_
    · have e : 1 / r ^ a = 3 * (1 / (3 * r ^ a)) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · have h₃ : 0 < 4 * ((4 * K : ℕ) : ℝ) * (3 * r ^ a) := by
        have : (1 : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * K)
        positivity
      have h₄ := Real.log_le_log h₃ hX
      rw [hpow (a + 2), Real.log_exp] at h₄
      push_cast at h₄ ⊢
      linarith
    · calc 4 * ((4 * K : ℕ) : ℝ) * (3 * r ^ a) * (Nt * ε) ≤ r ^ (a + 2) * (r * ε) := by gcongr
        _ = r ^ (a + 3) * ε := by ring
        _ ≤ 1 := hεb (a + 3) (by push_cast; linarith)
  · rw [div_le_one (by positivity)]
    exact hpa
  · have h₃ : (r₁ : ℝ) ^ (12 * (a + 9)) ≤ r ^ (12 * (a + 9)) := by gcongr
    have h₄ : ∀ n ≤ 12 * (a + 9) + 2, r ^ n ≤ r ^ (12 * (a + 9) + 2) := fun n hn => pow_le_pow_right₀ hr1 hn
    have h₅ : (r₁ : ℝ) ^ (1 / 4 : ℝ) ≤ r₁ := by
      conv_rhs => rw [← Real.rpow_one (r₁ : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr₁1' (by norm_num)
    calc 2 * (nD * b) + 4 * K * (Nt * β + 4 * K₁ * (r₁ : ℝ) ^ (12 * (a + 9))) + r ^ a
        ≤ 2 * (100 * r ^ 2 * r) + 12 * r * (r * r ^ 2 + 12 * r * r ^ (12 * (a + 9))) + r ^ a := by gcongr
      _ = 200 * r ^ 3 + 12 * r ^ 4 + 144 * r ^ (12 * (a + 9) + 2) + r ^ a := by ring
      _ ≤ 1000 * r ^ (12 * (a + 9) + 2) := by
          have := h₄ 3 (by omega)
          have := h₄ 4 (by omega)
          have := h₄ a (by omega)
          have : 0 ≤ r ^ (12 * (a + 9) + 2) := by positivity
          linarith
      _ ≤ r * r ^ (12 * (a + 9) + 2) := by gcongr
      _ = r ^ (12 * (a + 9) + 3) := by ring
      _ = Real.exp ((12 * (a + 9) + 3 : ℕ) * x) := hpow _
      _ ≤ Real.exp r₁ := by
          refine Real.exp_le_exp.mpr (le_trans ?_ (h₂.trans h₅))
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hC) hx0
          push_cast
          linarith

section Abstract
variable {μ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype ι] {N : ℕ} {a : μ → Fin N → ι → ℝ}
  {f : μ → Fin N → ℝ} {ε : ℝ} {Z Z₁ Z₂ : TrialConfig μ N ι → ℝ}

/-- **The expansion over all complete assignments**, Eq. (390). If every trial has the relative error `ε` and
the success fraction `1/3`, the value at the start is the weighted sum of the values at the complete
assignments, up to the relative error `treeError`. The weights do not depend on `Z`. -/
theorem abs_sum_sub_le (h : TrialEstimates a f ε (1 / 3) Z) (ha : ∀ j k i, 0 ≤ a j k i)
    (hf : ∀ j k, 0 ≤ f j k) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12) (hs : treeError (Fintype.card μ) N ε ≤ 2) :
    |∑ σ : μ → Fin N × ι, trialCoeff a f σ * Z (TrialConfig.done σ) - Z TrialConfig.start| ≤
      treeError (Fintype.card μ) N ε * Z TrialConfig.start := by
  refine (abs_sum_trials_sub_le h ha hf hε (by linarith) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right ?_ (h.nonneg _))
  set M := Fintype.card μ
  set y : ℝ := M * ((3 / 4) ^ N + N * ε) with hy
  have h₁ : (1 - 1 / 3 + ε : ℝ) ^ N ≤ (3 / 4) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₂ : (0 : ℝ) ≤ N * ε + (1 - 1 / 3 + ε) ^ N :=
    add_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have h₃ : treeError M N ε = 2 * y := rfl
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [h₃] at hs; linarith
  have h₄ : (1 + (N * ε + (1 - 1 / 3 + ε) ^ N)) ^ M ≤ Real.exp y := by
    calc (1 + (N * ε + (1 - 1 / 3 + ε) ^ N)) ^ M ≤ Real.exp ((3 / 4) ^ N + N * ε) ^ M := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          linarith [Real.add_one_le_exp ((3 / 4 : ℝ) ^ N + N * ε)]
      _ = _ := by rw [← Real.exp_nat_mul]
  have h₅ := Real.abs_exp_sub_one_le (x := y) (by rwa [abs_of_nonneg hy0])
  rw [abs_of_nonneg hy0] at h₅
  rw [h₃]
  linarith [(abs_le.mp h₅).2]

/-- **Comparison of two functions with the same weights.** If they are ordered on all complete assignments, up
to the factor `e^{-η}`, then they are ordered at the start, up to the error of the tree. -/
theorem start_ge (h₁ : TrialEstimates a f ε (1 / 3) Z₁) (h₂ : TrialEstimates a f ε (1 / 3) Z₂)
    (ha : ∀ j k i, 0 ≤ a j k i) (hf : ∀ j k, 0 ≤ f j k) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12)
    (hs : 3 * treeError (Fintype.card μ) N ε ≤ 1) {η : ℝ}
    (hcmp : ∀ σ, Real.exp (-η) * Z₂ (TrialConfig.done σ) ≤ Z₁ (TrialConfig.done σ)) :
    Real.exp (-η - 3 * treeError (Fintype.card μ) N ε) * Z₂ TrialConfig.start ≤ Z₁ TrialConfig.start := by
  set e := treeError (Fintype.card μ) N ε with he
  have he0 : 0 ≤ e := treeError_nonneg _ _ hε
  have b₁ := (abs_le.mp (abs_sum_sub_le h₁ ha hf hε hε' (by linarith))).2
  have b₂ := (abs_le.mp (abs_sum_sub_le h₂ ha hf hε hε' (by linarith))).1
  rw [← he] at b₁ b₂
  have h₃ : Real.exp (-η) * ∑ σ, trialCoeff a f σ * Z₂ (TrialConfig.done σ) ≤
      ∑ σ, trialCoeff a f σ * Z₁ (TrialConfig.done σ) := by
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    calc Real.exp (-η) * (trialCoeff a f σ * Z₂ (TrialConfig.done σ))
        = trialCoeff a f σ * (Real.exp (-η) * Z₂ (TrialConfig.done σ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcmp σ) (trialCoeff_nonneg ha hf σ)
  have hz := h₂.nonneg TrialConfig.start
  have hE := Real.exp_pos (-η)
  have hE' := Real.exp_pos (-(3 * e))
  -- the two relative errors cost the factor `e^{-3e}`
  have h₄ : (1 + e) * Real.exp (-(3 * e)) ≤ 1 - e := by
    have h₅ : 1 + e ≤ (1 - e) * Real.exp (3 * e) := by
      calc 1 + e ≤ (1 - e) * (1 + 3 * e) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (3 * e)]) (by linarith)
    calc (1 + e) * Real.exp (-(3 * e)) ≤ (1 - e) * Real.exp (3 * e) * Real.exp (-(3 * e)) :=
          mul_le_mul_of_nonneg_right h₅ hE'.le
      _ = 1 - e := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h₆ : Real.exp (-η) * ((1 - e) * Z₂ TrialConfig.start) ≤ (1 + e) * Z₁ TrialConfig.start :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hE.le) (h₃.trans (by linarith))
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + e)
  calc (1 + e) * (Real.exp (-η - 3 * e) * Z₂ TrialConfig.start)
      = Real.exp (-η) * ((1 + e) * Real.exp (-(3 * e)) * Z₂ TrialConfig.start) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (-η) * ((1 - e) * Z₂ TrialConfig.start) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ hz) hE.le
    _ ≤ _ := h₆

/-- **Comparison of the logarithms** of two positive functions with the same weights. -/
theorem log_ge (h₁ : TrialEstimates a f ε (1 / 3) Z₁) (h₂ : TrialEstimates a f ε (1 / 3) Z₂)
    (p₁ : ∀ c, 0 < Z₁ c) (p₂ : ∀ c, 0 < Z₂ c) (ha : ∀ j k i, 0 ≤ a j k i) (hf : ∀ j k, 0 ≤ f j k)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12) (hs : 3 * treeError (Fintype.card μ) N ε ≤ 1) {η : ℝ}
    (hcmp : ∀ σ, Real.log (Z₂ (TrialConfig.done σ)) - η ≤ Real.log (Z₁ (TrialConfig.done σ))) :
    Real.log (Z₂ TrialConfig.start) - η - 3 * treeError (Fintype.card μ) N ε ≤
      Real.log (Z₁ TrialConfig.start) := by
  have h := start_ge h₁ h₂ ha hf hε hε' hs (η := η) fun σ => by
    have h₃ := Real.exp_le_exp.mpr (hcmp σ)
    rwa [sub_eq_neg_add, Real.exp_add, Real.exp_log (p₂ _), Real.exp_log (p₁ _)] at h₃
  have h₄ := Real.log_le_log (mul_pos (Real.exp_pos _) (p₂ _)) h
  rw [Real.log_mul (Real.exp_pos _).ne' (p₂ _).ne', Real.log_exp] at h₄
  linarith

end Abstract

end TrialTree

/-! ### The hypothesis on one trial -/

/-- **The hypothesis on one trial**, part (E2): there are successes with weights, a failure operator and a
constant as in `RingData.IsTrial`. This is the conclusion of `exists_first_square`. -/
def RingData.HasTrial {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} (R : RingData L) (H : Interaction L q ρ₀ b) (D₂ : ℕ)
    (cap β ε : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → R.Opening q cap) (B : Op (Site L) q) (c : ℝ),
    R.IsTrial H D₂ β ε a ξ B c

namespace TrialTree

section Padding
variable {L q ρ₀ : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {R : RingData L} {D₂ : ℕ} {cap β ε : ℝ}

/-- There is at least one success. -/
theorem one_le_card {n : ℕ} {a : Fin n → ℝ} {ξ : Fin n → R.Opening q cap} {B : Op (Site L) q} {c : ℝ}
    (h : R.IsTrial H D₂ β ε a ξ B c) : 1 ≤ n := by
  have h₁ := h.success 0 isHermitian_zero (supportedOn_zero _) (by rw [norm_zero]; exact (Real.exp_pos _).le)
  by_contra h₂
  obtain rfl : n = 0 := by omega
  rw [univ_eq_empty, sum_empty] at h₁
  linarith [Real.exp_pos (Reg.pressure (∑ Z ∈ R.nearTerms ρ₀, H.term Z + 0))]

/-- The list of the successes can be made longer, with the weight zero for the new entries. -/
theorem exists_padded (h : R.HasTrial H D₂ cap β ε) :
    ∃ n : ℕ, ∀ n' ≥ n, ∃ (a : Fin n' → ℝ) (ξ : Fin n' → R.Opening q cap) (B : Op (Site L) q) (c : ℝ),
      R.IsTrial H D₂ β ε a ξ B c := by
  obtain ⟨n, a, ξ, B, c, h⟩ := h
  have hn := one_le_card h
  refine ⟨n, fun n' hn' => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn'
  have key : ∀ f : R.Opening q cap → ℝ, ∑ j, Fin.append a (fun _ : Fin k => 0) j *
      f (Fin.append ξ (fun _ : Fin k => ξ ⟨0, hn⟩) j) = ∑ j, a j * f (ξ j) := fun f => by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, zero_mul, sum_const_zero, add_zero]
  refine ⟨Fin.append a fun _ => 0, Fin.append ξ fun _ => ξ ⟨0, hn⟩, B, c, ?_, h.herm, h.supp, h.norm_le,
    fun T h₁ h₂ h₃ => ?_, fun T h₁ h₂ h₃ => ?_⟩
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · rw [Fin.append_left]; exact h.nonneg j
    · rw [Fin.append_right]
  · rw [key fun x => Real.exp (Reg.pressure (R.opened H (R.nearTerms ρ₀) x.1.1 x.1.2 + T))]
    exact h.balance T h₁ h₂ h₃
  · rw [key fun x => Real.exp (Reg.pressure (R.opened H (R.nearTerms ρ₀) x.1.1 x.1.2 + T))]
    exact h.success T h₁ h₂ h₃

end Padding

end TrialTree

/-! ### The Hamiltonians of the complete assignments -/

section Defs
variable {L : ℕ} [NeZero L] {M : Type*} {Nt : ℕ}

/-- **A complete assignment**: at every mark the successful trial and an opening of its first ring, with
admissible fields of norm at most `cap`. -/
abbrev Successes (R₁ : M → Fin Nt → RingData L) (q : ℕ) (cap : ℝ) : Type _ :=
  ∀ μ, (i : Fin Nt) × (R₁ μ i).Opening q cap

/-- **The ordinary terms that are left** after the trials. At every mark they do not meet the disks of the
failed trials, and they are outer terms for the opening of the successful first ring. -/
def KeptTerm {q : ℕ} {cap : ℝ} (R₁ : M → Fin Nt → RingData L) (D₂ : ℕ) (τ : Successes R₁ q cap)
    (Z : Finset (Site L)) : Prop :=
  ∀ μ, (∀ i < (τ μ).1, Disjoint Z ((R₁ μ i).trialDisk D₂)) ∧ (R₁ μ (τ μ).1).IsOuter (τ μ).2.1.1 Z

open Classical in
/-- **The Hamiltonian of a complete assignment**: the ordinary terms that are left, plus the operators `B μ i`
of the failed trials, minus the fields of the successful first rings. -/
def treeHam [Fintype M] {q ρ₀ : ℕ} {b cap : ℝ} (H : Interaction L q ρ₀ b) (F : Finset (Finset (Site L)))
    (R₁ : M → Fin Nt → RingData L) (D₂ : ℕ) (B : M → Fin Nt → Op (Site L) q) (τ : Successes R₁ q cap) :
    Op (Site L) q :=
  ∑ Z ∈ F with KeptTerm R₁ D₂ τ Z, H.term Z + ∑ μ, ∑ i with i < (τ μ).1, B μ i - ∑ μ, ∑ α, (τ μ).2.1.2 α

/-- **The setting for the tree of trials.** The ordinary terms are `H.term Z`, `Z ∈ F`, in the region `W`. The
far operators act on `Y`. The disk of the trial with the first ring `R₁ μ i` of radius `r` has the radius
`r + D₂`. -/
structure TreeSetting (ρ₀ : ℕ) (F : Finset (Finset (Site L))) (W Y : Finset (Site L))
    (R₁ : M → Fin Nt → RingData L) (D₂ : ℕ) : Prop where
  terms : ∀ Z ∈ F, Z.Nonempty ∧ Z ⊆ W
  range_le : ∀ μ i, ρ₀ ≤ (R₁ μ i).r₀
  disk_le : ∀ μ i, 2 * D₂ ≤ (R₁ μ i).r
  /-- All terms near a first ring are present at the start. -/
  near : ∀ μ i, (R₁ μ i).nearTerms ρ₀ ⊆ F
  /-- The first squares of different trials are far from each other. -/
  separated : ∀ μ i ν j, (μ, i) ≠ (ν, j) →
    3 * ((R₁ μ i).r + (R₁ ν j).r) ≤ supDist (R₁ μ i).c (R₁ ν j).c
  /-- The far operators act beyond the radius `5 r / 2` of all first rings. -/
  far : ∀ μ i, ∀ p ∈ Y, 5 * (R₁ μ i).r < 2 * (R₁ μ i).rho p

end Defs

namespace TrialTree

/-! ### Geometry -/

section Geometry
variable {L : ℕ} [NeZero L] {M : Type*} {Nt ρ₀ : ℕ} {F : Finset (Finset (Site L))} {W Y : Finset (Site L)}
  {R₁ : M → Fin Nt → RingData L} {D₂ : ℕ} {R : RingData L}

/-- The region of a trial. All changes that the trial makes act here. -/
def region (R : RingData L) : Finset (Site L) := {p | R.rho p ≤ 3 * R.r}

/-- The sites beyond the radius `5 r / 2`. -/
def remote (R : RingData L) : Finset (Site L) := {p | 5 * R.r < 2 * R.rho p}

theorem mem_region {p : Site L} : p ∈ region R ↔ R.rho p ≤ 3 * R.r := mem_filter_univ p

theorem mem_remote {p : Site L} : p ∈ remote R ↔ 5 * R.r < 2 * R.rho p := mem_filter_univ p

theorem small_le (R : RingData L) : 1000 * (R.w + R.hmax + R.r₀) ≤ R.r ∧ 1 ≤ R.r := by
  have := R.scales
  omega

/-- The terms near a first ring lie in its region. -/
theorem subset_region (hρ : ρ₀ ≤ R.r₀) {Z : Finset (Site L)} (hZ : Z ∈ R.nearTerms ρ₀) : Z ⊆ region R :=
  fun q hq => by
    obtain ⟨h₁, p, hp, h₂⟩ := RingData.mem_nearTerms.mp hZ
    have h₃ := h₁ q hq p hp
    have h₄ := R.rho_le_add q p
    have h₅ := supDist_le_dist q p
    have h₆ := small_le R
    rw [mem_region]
    omega

theorem fld_subset_region (σ : R.Choice) (α : R.Arc) : R.fld σ α ⊆ region R := fun p hp => by
  have h₁ := (RingData.rho_of_mem_fld hp).2
  have h₂ := small_le R
  rw [mem_region]
  omega

/-- A term away from a first ring is an outer term for all openings of this ring. -/
theorem isOuter_of_remote (σ : R.Choice) {Z : Finset (Site L)} (hne : Z.Nonempty)
    (h : ∀ p ∈ Z, 5 * R.r < 2 * R.rho p) : R.IsOuter σ Z := by
  have h₁ : ∀ p ∈ Z, R.Occ σ p ∧ R.lev σ p ≤ -40 := fun p hp =>
    RingData.lev_le_of_exterior (by have := h p hp; omega)
  obtain ⟨p, hp⟩ := hne
  exact ⟨fun p hp => (h₁ p hp).1, p, hp, by linarith [(h₁ p hp).2]⟩

/-- The region of a trial is remote for all other trials. -/
theorem region_subset_remote (h : TreeSetting ρ₀ F W Y R₁ D₂) {μ ν : M} {i j : Fin Nt}
    (hne : (μ, i) ≠ (ν, j)) : region (R₁ ν j) ⊆ remote (R₁ μ i) := fun p hp => by
  have h₁ := h.separated μ i ν j hne
  have h₂ := mem_region.mp hp
  have h₃ := SeparatedSigns.supDist_triangle (R₁ μ i).c p (R₁ ν j).c
  rw [SeparatedSigns.supDist_comm (R₁ μ i).c p] at h₃
  have h₄ : supDist p (R₁ μ i).c = (R₁ μ i).rho p := rfl
  have h₅ : supDist p (R₁ ν j).c = (R₁ ν j).rho p := rfl
  have h₆ := small_le (R₁ μ i)
  rw [mem_remote]
  omega

/-- No ordinary term is near two first rings. -/
theorem disjoint_nearTerms (h : TreeSetting ρ₀ F W Y R₁ D₂) {μ ν : M} {i j : Fin Nt}
    (hne : (μ, i) ≠ (ν, j)) : Disjoint ((R₁ μ i).nearTerms ρ₀) ((R₁ ν j).nearTerms ρ₀) := by
  refine disjoint_left.mpr fun Z h₁ h₂ => ?_
  obtain ⟨-, p, hp, h₃⟩ := RingData.mem_nearTerms.mp h₁
  have h₄ := mem_remote.mp (region_subset_remote h hne (subset_region (h.range_le ν j) h₂ hp))
  omega

end Geometry

/-! ### The changes made by one trial -/

section Changes
variable {L : ℕ} [NeZero L] {M : Type*} {Nt n q ρ₀ : ℕ} {b cap β : ℝ} {D₂ : ℕ}

/-- **The changes of the Hamiltonian in the trials.** A success replaces the ordinary terms near the first
ring by the opened Hamiltonian. A failure deletes the terms that meet the disk of the trial and adds the
failure operator. -/
def changes (H : Interaction L q ρ₀ b) (R₁ : M → Fin Nt → RingData L) (D₂ : ℕ)
    (B : M → Fin Nt → Op (Site L) q) (ξ : ∀ μ i, Fin n → (R₁ μ i).Opening q cap) :
    TrialChanges M Nt (Fin n) (Word (Site L) q) where
  hit μ i j := (R₁ μ i).opened H ((R₁ μ i).nearTerms ρ₀) (ξ μ i j).1.1 (ξ μ i j).1.2 -
    ∑ Z ∈ (R₁ μ i).nearTerms ρ₀, H.term Z
  fail μ i := B μ i - ∑ Z ∈ (R₁ μ i).nearTerms ρ₀ with ¬ Disjoint Z ((R₁ μ i).trialDisk D₂), H.term Z

variable {H : Interaction L q ρ₀ b} {R : RingData L}

/-- The total norm of the ordinary terms near a first ring. -/
def nearNorm (H : Interaction L q ρ₀ b) (R : RingData L) : ℝ := ∑ Z ∈ R.nearTerms ρ₀, ‖H.term Z‖

theorem nearNorm_nonneg : 0 ≤ nearNorm H R := sum_nonneg fun _ _ => norm_nonneg _

theorem norm_sum_filter_le (P : Finset (Site L) → Prop) [DecidablePred P] :
    ‖∑ Z ∈ R.nearTerms ρ₀ with P Z, H.term Z‖ ≤ nearNorm H R :=
  (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)

theorem opened_sub_eq (σ : R.Choice) (P : R.Arc → Op (Site L) q) :
    R.opened H (R.nearTerms ρ₀) σ P - ∑ Z ∈ R.nearTerms ρ₀, H.term Z =
      -∑ Z ∈ R.nearTerms ρ₀ with ¬ R.IsOuter σ Z, H.term Z - ∑ α, P α := by
  rw [RingData.opened, ← sum_filter_add_sum_filter_not (R.nearTerms ρ₀) (R.IsOuter σ) H.term]
  abel

/-- The change made by a success. -/
theorem hit_facts (hρ : ρ₀ ≤ R.r₀) (ξ : R.Opening q cap) :
    (R.opened H (R.nearTerms ρ₀) ξ.1.1 ξ.1.2 - ∑ Z ∈ R.nearTerms ρ₀, H.term Z).IsHermitian ∧
      SupportedOn (region R) (R.opened H (R.nearTerms ρ₀) ξ.1.1 ξ.1.2 - ∑ Z ∈ R.nearTerms ρ₀, H.term Z) ∧
      ‖R.opened H (R.nearTerms ρ₀) ξ.1.1 ξ.1.2 - ∑ Z ∈ R.nearTerms ρ₀, H.term Z‖ ≤
        nearNorm H R + Fintype.card R.Arc * cap := by
  rw [opened_sub_eq]
  refine ⟨((EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).neg).sub
    (EvoAux.isHermitian_sum fun α _ => (ξ.2 α).1), ?_, ?_⟩
  · refine (SupportedOn.neg (SupportedOn.sum fun Z hZ => ?_)).sub (SupportedOn.sum fun α _ => ?_)
    · exact (H.support Z).mono (subset_region hρ (mem_filter.mp hZ).1)
    · exact (ξ.2 α).2.1.mono (fld_subset_region _ α)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]; exact norm_sum_filter_le _
    · refine (norm_sum_le _ _).trans ?_
      have := sum_le_card_nsmul univ (fun α => ‖ξ.1.2 α‖) cap fun α _ => (ξ.2 α).2.2
      rwa [nsmul_eq_mul, card_univ] at this

/-- The change made by a failure. -/
theorem fail_facts (hρ : ρ₀ ≤ R.r₀) {B : Op (Site L) q} (hB : B.IsHermitian)
    (sB : SupportedOn ({p | R.r + D₂ < R.rho p ∧ R.rho p ≤ 2 * R.r} : Finset (Site L)) B) (nB : ‖B‖ ≤ β) :
    (B - ∑ Z ∈ R.nearTerms ρ₀ with ¬ Disjoint Z (R.trialDisk D₂), H.term Z).IsHermitian ∧
      SupportedOn (region R) (B - ∑ Z ∈ R.nearTerms ρ₀ with ¬ Disjoint Z (R.trialDisk D₂), H.term Z) ∧
      ‖B - ∑ Z ∈ R.nearTerms ρ₀ with ¬ Disjoint Z (R.trialDisk D₂), H.term Z‖ ≤ β + nearNorm H R := by
  refine ⟨hB.sub (EvoAux.isHermitian_sum fun Z _ => H.hermitian Z), ?_, ?_⟩
  · refine (sB.mono fun p hp => ?_).sub
      (SupportedOn.sum fun Z hZ => (H.support Z).mono (subset_region hρ (mem_filter.mp hZ).1))
    have := ((mem_filter_univ p).mp hp).2
    rw [mem_region]
    omega
  · exact (norm_sub_le _ _).trans (add_le_add nB (norm_sum_filter_le _))

end Changes

/-! ### The far operator of a state -/

section Far
variable {L : ℕ} [NeZero L] {M : Type*} {Nt n q ρ₀ : ℕ} {b cap β : ℝ} {F : Finset (Finset (Site L))}
  {W Y : Finset (Site L)} {R₁ : M → Fin Nt → RingData L} {D₂ : ℕ} {H : Interaction L q ρ₀ b}
  {B : M → Fin Nt → Op (Site L) q} {ξ : ∀ μ i, Fin n → (R₁ μ i).Opening q cap}

/-- The norm of the total change at one mark. -/
theorem norm_atMark_le (hcap : 0 ≤ cap) (hβ : 0 ≤ β) {A : ℝ}
    (hhit : ∀ ν i j, ‖(changes H R₁ D₂ B ξ).hit ν i j‖ ≤
      nearNorm H (R₁ ν i) + Fintype.card (R₁ ν i).Arc * cap)
    (hfail : ∀ ν i, ‖(changes H R₁ D₂ B ξ).fail ν i‖ ≤ β + nearNorm H (R₁ ν i))
    (hA : ∀ μ i, (Fintype.card (R₁ μ i).Arc : ℝ) ≤ A) (hA0 : 0 ≤ A) (ν : M) (s : TrialState Nt (Fin n)) :
    ‖(changes H R₁ D₂ B ξ).atMark ν s‖ ≤ Nt * β + A * cap + ∑ i, nearNorm H (R₁ ν i) := by
  have e : ∑ i : Fin Nt, (β + nearNorm H (R₁ ν i)) = Nt * β + ∑ i, nearNorm H (R₁ ν i) := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : ∀ i, 0 ≤ β + nearNorm H (R₁ ν i) := fun i => add_nonneg hβ nearNorm_nonneg
  have hAc : 0 ≤ A * cap := mul_nonneg hA0 hcap
  have hs : ∀ P : Fin Nt → Prop, ∀ _ : DecidablePred P, ‖∑ i with P i, (changes H R₁ D₂ B ξ).fail ν i‖ ≤
      ∑ i with P i, (β + nearNorm H (R₁ ν i)) := fun P _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hfail ν i)
  cases s with
  | fail k =>
    refine (hs (fun i => i.val < k) _).trans ?_
    have := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : Fin Nt => i.val < k) univ)
      fun i _ _ => h0 i
    linarith
  | hit k j =>
    refine (norm_add_le _ _).trans ((add_le_add (hs (fun i => i < k) _) (hhit ν k j)).trans ?_)
    have h₁ : ∑ i with i < k, (β + nearNorm H (R₁ ν i)) + (β + nearNorm H (R₁ ν k)) ≤
        ∑ i, (β + nearNorm H (R₁ ν i)) := by
      have h₃ := sum_insert (s := ({i | i < k} : Finset (Fin Nt))) (a := k)
        (f := fun i => β + nearNorm H (R₁ ν i)) (by simp)
      rw [add_comm, ← h₃]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h0 i
    have h₂ : (Fintype.card (R₁ ν k).Arc : ℝ) * cap ≤ A * cap := mul_le_mul_of_nonneg_right (hA ν k) hcap
    linarith

/-- The total norm of the ordinary terms. -/
theorem sum_norm_le (H : Interaction L q ρ₀ b) (h : TreeSetting ρ₀ F W Y R₁ D₂) :
    ∑ Z ∈ F, ‖H.term Z‖ ≤ #W * b := by
  refine (sum_le_sum_of_subset_of_nonneg (t := {Z | (id Z ∩ W).Nonempty}) (fun Z hZ => ?_)
    fun _ _ _ => norm_nonneg _).trans (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖)
      (S := id) (X := W) (b := b) (fun _ _ => norm_nonneg _) fun x _ => H.strength x)
  obtain ⟨⟨p, hp⟩, h₁⟩ := h.terms Z hZ
  exact mem_filter.mpr ⟨mem_univ _, p, mem_inter.mpr ⟨hp, h₁ hp⟩⟩

variable [Fintype M] [DecidableEq M]

/-- The total norm of the ordinary terms near all first rings. -/
theorem sum_nearNorm_le (h : TreeSetting ρ₀ F W Y R₁ D₂) :
    ∑ μ, ∑ i, nearNorm H (R₁ μ i) ≤ ∑ Z ∈ F, ‖H.term Z‖ := by
  rw [← Fintype.sum_prod_type']
  unfold nearNorm
  rw [← sum_biUnion fun x _ y _ hxy => disjoint_nearTerms h hxy]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun x _ => h.near x.1 x.2)
    fun _ _ _ => norm_nonneg _

/-- **The far operator of a state.** In every state in which the trial `(μ, i)` is untouched, the Hamiltonian
is the sum of the ordinary terms near its first ring and of an operator `T` beyond the radius `5 r / 2`. The
operator `T` contains the other ordinary terms, the changes made by the other trials, and the far operator
`X`. -/
theorem exists_far_operator (h : TreeSetting ρ₀ F W Y R₁ D₂) {A B₀ : ℝ} (hcap : 0 ≤ cap) (hβ : 0 ≤ β)
    (hB : ∀ μ i, (B μ i).IsHermitian ∧
      SupportedOn ({p | (R₁ μ i).r + D₂ < (R₁ μ i).rho p ∧ (R₁ μ i).rho p ≤ 2 * (R₁ μ i).r} : Finset (Site L))
        (B μ i) ∧ ‖B μ i‖ ≤ β)
    (hA : ∀ μ i, (Fintype.card (R₁ μ i).Arc : ℝ) ≤ A) {X : Op (Site L) q} (hX : X.IsHermitian)
    (sX : SupportedOn Y X) (nX : ‖X‖ ≤ B₀) {c : TrialConfig M Nt (Fin n)} {μ : M} {i : Fin Nt}
    (hc : c μ = .fail i) :
    ∃ T : Op (Site L) q, (changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) c =
        ∑ Z ∈ (R₁ μ i).nearTerms ρ₀, H.term Z + T ∧
      T.IsHermitian ∧ SupportedOn (remote (R₁ μ i)) T ∧
      ‖T‖ ≤ 2 * (#W * b) + Fintype.card M * (Nt * β + A * cap) + B₀ := by
  classical
  set D := changes H R₁ D₂ B ξ with hD
  have hhit : ∀ ν k j, (D.hit ν k j).IsHermitian ∧ SupportedOn (region (R₁ ν k)) (D.hit ν k j) ∧
      ‖D.hit ν k j‖ ≤ nearNorm H (R₁ ν k) + Fintype.card (R₁ ν k).Arc * cap := fun ν k j =>
    hit_facts (H := H) (h.range_le ν k) (ξ ν k j)
  have hfail : ∀ ν k, (D.fail ν k).IsHermitian ∧ SupportedOn (region (R₁ ν k)) (D.fail ν k) ∧
      ‖D.fail ν k‖ ≤ β + nearNorm H (R₁ ν k) := fun ν k =>
    fail_facts (H := H) (h.range_le ν k) (hB ν k).1 (hB ν k).2.1 (hB ν k).2.2
  have hA0 : 0 ≤ A := (Nat.cast_nonneg _).trans (hA μ i)
  -- the changes made by the other trials act on the remote sites
  have hQ : ∀ ν, (D.atMark ν (c ν)).IsHermitian ∧
      SupportedOn (remote (R₁ μ i)) (D.atMark ν (c ν)) := fun ν => by
    refine D.atMark_induction (fun K => K.IsHermitian ∧ SupportedOn (remote (R₁ μ i)) K)
      ⟨isHermitian_zero, supportedOn_zero _⟩ (fun _ _ h₁ h₂ => ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩) ν (c ν)
      (fun k hk => ⟨(hfail ν k).1, (hfail ν k).2.1.mono (region_subset_remote h fun e => ?_)⟩)
      (fun k j hk => ⟨(hhit ν k j).1, (hhit ν k j).2.1.mono (region_subset_remote h fun e => ?_)⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact lt_irrefl _ (hk _ hc)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hc] at hk
      cases hk
  refine ⟨∑ Z ∈ F \ (R₁ μ i).nearTerms ρ₀, H.term Z + X + ∑ ν, D.atMark ν (c ν), ?_, ?_, ?_, ?_⟩
  · rw [TrialChanges.ham, ← sum_sdiff (h.near μ i)]
    abel
  · exact ((EvoAux.isHermitian_sum fun Z _ => H.hermitian Z).add hX).add
      (EvoAux.isHermitian_sum fun ν _ => (hQ ν).1)
  · refine ((SupportedOn.sum fun Z hZ => ?_).add (sX.mono fun p hp => mem_remote.mpr (h.far μ i p hp))).add
      (SupportedOn.sum fun ν _ => (hQ ν).2)
    by_cases h₀ : H.term Z = 0
    · rw [h₀]; exact supportedOn_zero _
    · refine (H.support Z).mono fun p hp => mem_remote.mpr ?_
      by_contra h₁
      exact (mem_sdiff.mp hZ).2 (RingData.mem_nearTerms.mpr ⟨H.range Z h₀, p, hp, by omega⟩)
  · have h₁ : ‖∑ Z ∈ F \ (R₁ μ i).nearTerms ρ₀, H.term Z‖ ≤ #W * b :=
      (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => norm_nonneg _).trans
        (sum_norm_le H h))
    have h₂ : ‖∑ ν, D.atMark ν (c ν)‖ ≤ Fintype.card M * (Nt * β + A * cap) + #W * b := by
      calc ‖∑ ν, D.atMark ν (c ν)‖ ≤ ∑ ν, (Nt * β + A * cap + ∑ k, nearNorm H (R₁ ν k)) :=
            (norm_sum_le _ _).trans (sum_le_sum fun ν _ => norm_atMark_le hcap hβ
              (fun ν k j => (hhit ν k j).2.2) (fun ν k => (hfail ν k).2.2) hA hA0 ν (c ν))
        _ = Fintype.card M * (Nt * β + A * cap) + ∑ ν, ∑ k, nearNorm H (R₁ ν k) := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        _ ≤ _ := by
            have := (sum_nearNorm_le (H := H) h).trans (sum_norm_le H h)
            linarith
    have h₃ := norm_add_le (∑ Z ∈ F \ (R₁ μ i).nearTerms ρ₀, H.term Z + X) (∑ ν, D.atMark ν (c ν))
    have h₄ := norm_add_le (∑ Z ∈ F \ (R₁ μ i).nearTerms ρ₀, H.term Z) X
    linarith

end Far

/-! ### The estimates for all trials -/

section Tree
variable {L : ℕ} [NeZero L] {M : Type*} [Fintype M] [DecidableEq M] {Nt n q ρ₀ : ℕ} {b cap β ε : ℝ}
  {F : Finset (Finset (Site L))} {W Y : Finset (Site L)} {R₁ : M → Fin Nt → RingData L} {D₂ : ℕ}
  {H : Interaction L q ρ₀ b} {B : M → Fin Nt → Op (Site L) q}
  {ξ : ∀ μ i, Fin n → (R₁ μ i).Opening q cap} {X : Op (Site L) q}

/-- **The one-step identity in every state.** The hypotheses of the abstract tree hold for the partition
functions of all states, with weights that do not depend on the far operator `X`. -/
theorem trialEstimates (h : TreeSetting ρ₀ F W Y R₁ D₂) {A B₀ : ℝ} (hcap : 0 ≤ cap) (hβ : 0 ≤ β)
    {a : M → Fin Nt → Fin n → ℝ} {cf : M → Fin Nt → ℝ}
    (trial : ∀ μ i, (R₁ μ i).IsTrial H D₂ β ε (a μ i) (ξ μ i) (B μ i) (cf μ i))
    (hA : ∀ μ i, (Fintype.card (R₁ μ i).Arc : ℝ) ≤ A)
    (hM : ∀ μ i, 2 * (#W * b) + Fintype.card M * (Nt * β + A * cap) + B₀ ≤ Real.exp (R₁ μ i).r)
    (hX : X.IsHermitian) (sX : SupportedOn Y X) (nX : ‖X‖ ≤ B₀) :
    TrialEstimates a (fun μ i => Real.exp (cf μ i)) ε (1 / 3) fun c =>
      Real.exp (Reg.pressure ((changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) c)) := by
  have key : ∀ (c : TrialConfig M Nt (Fin n)) (μ : M) (i : Fin Nt), c μ = .fail i →
      ∃ T : Op (Site L) q, T.IsHermitian ∧
        SupportedOn ({p | 2 * (R₁ μ i).r ≤ (R₁ μ i).rho p} : Finset (Site L)) T ∧
        ‖T‖ ≤ Real.exp (R₁ μ i).r ∧
        (changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) c =
          ∑ Z ∈ (R₁ μ i).nearTerms ρ₀, H.term Z + T ∧
        (∀ j, (changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) (Function.update c μ (.hit i j)) =
          (R₁ μ i).opened H ((R₁ μ i).nearTerms ρ₀) (ξ μ i j).1.1 (ξ μ i j).1.2 + T) ∧
        (changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) (Function.update c μ (.fail (i + 1))) =
          ∑ Z ∈ (R₁ μ i).nearTerms ρ₀ with Disjoint Z ((R₁ μ i).trialDisk D₂), H.term Z + B μ i + T := by
    intro c μ i hc
    obtain ⟨T, e, h₁, h₂, h₃⟩ := exists_far_operator (ξ := ξ) h hcap hβ
      (fun μ i => ⟨(trial μ i).herm, (trial μ i).supp, (trial μ i).norm_le⟩) hA hX sX nX hc
    refine ⟨T, h₁, h₂.mono fun p hp => (mem_filter_univ p).mpr ?_, h₃.trans (hM μ i), e, fun j => ?_, ?_⟩
    · have := mem_remote.mp hp
      omega
    · rw [TrialChanges.ham_hit _ _ hc, e]
      change _ + ((R₁ μ i).opened H ((R₁ μ i).nearTerms ρ₀) (ξ μ i j).1.1 (ξ μ i j).1.2 -
        ∑ Z ∈ (R₁ μ i).nearTerms ρ₀, H.term Z) = _
      abel
    · rw [TrialChanges.ham_fail _ _ hc, e, ← sum_filter_add_sum_filter_not ((R₁ μ i).nearTerms ρ₀)
        (fun Z => Disjoint Z ((R₁ μ i).trialDisk D₂)) H.term]
      change _ + (B μ i - ∑ Z ∈ (R₁ μ i).nearTerms ρ₀ with ¬ Disjoint Z ((R₁ μ i).trialDisk D₂), H.term Z) = _
      abel
  refine ⟨fun c => (Real.exp_pos _).le, fun c μ i hc => ?_, fun c μ i hc => ?_⟩
  · obtain ⟨T, h₁, h₂, h₃, e₁, e₂, e₃⟩ := key c μ i hc
    simp only [e₁, e₂, e₃]
    rw [← Real.exp_add]
    exact (trial μ i).balance T h₁ h₂ h₃
  · obtain ⟨T, h₁, h₂, h₃, e₁, e₂, -⟩ := key c μ i hc
    simp only [e₁, e₂]
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (trial μ i).success T h₁ h₂ h₃

/-! ### The Hamiltonian of a complete assignment -/

/-- The openings that a complete assignment of indices selects. -/
def successes (ξ : ∀ μ i, Fin n → (R₁ μ i).Opening q cap) (σ : M → Fin Nt × Fin n) : Successes R₁ q cap :=
  fun μ => ⟨(σ μ).1, ξ μ (σ μ).1 (σ μ).2⟩

open Classical in
/-- The terms that the trial `x` deletes, for a complete assignment. -/
def deleted (ρ₀ D₂ : ℕ) (ξ : ∀ μ i, Fin n → (R₁ μ i).Opening q cap) (σ : M → Fin Nt × Fin n)
    (x : M × Fin Nt) : Finset (Finset (Site L)) :=
  {Z ∈ (R₁ x.1 x.2).nearTerms ρ₀ | (x.2 < (σ x.1).1 ∧ ¬ Disjoint Z ((R₁ x.1 x.2).trialDisk D₂)) ∨
    (x.2 = (σ x.1).1 ∧ ¬ (R₁ x.1 x.2).IsOuter (ξ x.1 x.2 (σ x.1).2).1.1 Z)}

theorem deleted_subset (σ : M → Fin Nt × Fin n) (x : M × Fin Nt) :
    deleted ρ₀ D₂ ξ σ x ⊆ (R₁ x.1 x.2).nearTerms ρ₀ := by
  unfold deleted; exact filter_subset _ _

open Classical in
/-- **The ordinary terms that are left** are those that no trial deletes. A term that does not vanish and is
not near any first ring is an outer term for all of them. -/
theorem sum_kept (h : TreeSetting ρ₀ F W Y R₁ D₂) (σ : M → Fin Nt × Fin n) :
    ∑ Z ∈ F with KeptTerm R₁ D₂ (successes ξ σ) Z, H.term Z =
      ∑ Z ∈ F, H.term Z - ∑ x, ∑ Z ∈ deleted ρ₀ D₂ ξ σ x, H.term Z := by
  rw [← sum_biUnion fun x _ y _ hxy =>
      (disjoint_nearTerms h hxy).mono (deleted_subset σ x) (deleted_subset σ y),
    ← sum_filter_add_sum_filter_not F (KeptTerm R₁ D₂ (successes ξ σ)) H.term, eq_sub_iff_add_eq,
    add_right_inj]
  refine sum_subset (fun Z hZ => ?_) fun Z hZ hZ' => ?_
  · obtain ⟨⟨μ, i⟩, -, hZ⟩ := mem_biUnion.mp hZ
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hZ
    refine mem_filter.mpr ⟨h.near μ i h₁, fun hK => ?_⟩
    rcases h₂ with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
    · exact h₃ ((hK μ).1 i h₂)
    · dsimp only at h₂ h₃
      subst h₂
      exact h₃ (hK μ).2
  · by_contra h₀
    obtain ⟨hF, hK⟩ := mem_filter.mp hZ
    have hd := H.range Z h₀
    apply hZ'
    unfold KeptTerm at hK
    push Not at hK
    obtain ⟨μ, hK⟩ := hK
    by_cases h₁ : ∀ i < (successes ξ σ μ).1, Disjoint Z ((R₁ μ i).trialDisk D₂)
    · -- the term is not an outer term for the successful first ring
      have h₂ := hK h₁
      refine mem_biUnion.mpr ⟨(μ, (σ μ).1), mem_univ _, mem_filter.mpr
        ⟨RingData.mem_nearTerms.mpr ⟨hd, ?_⟩, Or.inr ⟨rfl, h₂⟩⟩⟩
      by_contra h₃
      push Not at h₃
      exact h₂ (isOuter_of_remote _ (h.terms Z hF).1 h₃)
    · -- the term meets the disk of a failed trial
      push Not at h₁
      obtain ⟨i, hi, h₂⟩ := h₁
      refine mem_biUnion.mpr ⟨(μ, i), mem_univ _, mem_filter.mpr
        ⟨RingData.mem_nearTerms.mpr ⟨hd, ?_⟩, Or.inl ⟨hi, h₂⟩⟩⟩
      obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp h₂
      have h₃ := RingData.mem_trialDisk.mp hp'
      have h₄ := h.disk_le μ i
      dsimp only
      exact ⟨p, hp, by omega⟩

/-- **The Hamiltonian after all trials.** The changes that belong to a complete assignment lead to `treeHam`.
-/
theorem ham_done (h : TreeSetting ρ₀ F W Y R₁ D₂) (σ : M → Fin Nt × Fin n) :
    (changes H R₁ D₂ B ξ).ham (∑ Z ∈ F, H.term Z + X) (TrialConfig.done σ) =
      treeHam H F R₁ D₂ B (successes ξ σ) + X := by
  classical
  have e : ∀ μ, (changes H R₁ D₂ B ξ).atMark μ (TrialConfig.done σ μ) =
      ∑ i with i < (σ μ).1, B μ i - ∑ α, (ξ μ (σ μ).1 (σ μ).2).1.2 α -
        ∑ i, ∑ Z ∈ deleted ρ₀ D₂ ξ σ (μ, i), H.term Z := by
    intro μ
    set k := (σ μ).1 with hk
    have h₁ : ∑ i with i < k, ∑ Z ∈ deleted ρ₀ D₂ ξ σ (μ, i), H.term Z =
        ∑ i with i < k, ∑ Z ∈ (R₁ μ i).nearTerms ρ₀ with ¬ Disjoint Z ((R₁ μ i).trialDisk D₂), H.term Z := by
      refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
      have hi := (mem_filter.mp hi).2
      refine filter_congr fun Z _ =>
        ⟨fun h₂ => h₂.elim (fun h₂ => h₂.2) fun h₂ => ?_, fun h₂ => Or.inl ⟨hi, h₂⟩⟩
      exact absurd h₂.1 hi.ne
    have h₂ : ∑ i with ¬ i < k, ∑ Z ∈ deleted ρ₀ D₂ ξ σ (μ, i), H.term Z =
        ∑ Z ∈ (R₁ μ k).nearTerms ρ₀ with ¬ (R₁ μ k).IsOuter (ξ μ k (σ μ).2).1.1 Z, H.term Z := by
      rw [sum_eq_single k]
      · refine sum_congr (filter_congr fun Z _ => ⟨fun h₂ => h₂.elim (fun h₂ => absurd h₂.1 (lt_irrefl _))
          fun h₂ => h₂.2, fun h₂ => Or.inr ⟨rfl, h₂⟩⟩) fun _ _ => rfl
      · intro i hi hne
        have hi := (mem_filter.mp hi).2
        refine sum_eq_zero fun Z hZ => ?_
        rcases (mem_filter.mp hZ).2 with h₂ | h₂
        · exact absurd h₂.1 hi
        · exact absurd h₂.1 hne
      · intro h₂
        exact absurd (mem_filter.mpr ⟨mem_univ k, lt_irrefl k⟩) h₂
    rw [← sum_filter_add_sum_filter_not univ (fun i => i < k)
      fun i => ∑ Z ∈ deleted ρ₀ D₂ ξ σ (μ, i), H.term Z, h₁, h₂]
    change ∑ i with i < k, (B μ i -
        ∑ Z ∈ (R₁ μ i).nearTerms ρ₀ with ¬ Disjoint Z ((R₁ μ i).trialDisk D₂), H.term Z) +
      ((R₁ μ k).opened H ((R₁ μ k).nearTerms ρ₀) (ξ μ k (σ μ).2).1.1 (ξ μ k (σ μ).2).1.2 -
        ∑ Z ∈ (R₁ μ k).nearTerms ρ₀, H.term Z) = _
    rw [opened_sub_eq, sum_sub_distrib]
    abel
  have e₁ : treeHam H F R₁ D₂ B (successes ξ σ) = ∑ Z ∈ F with KeptTerm R₁ D₂ (successes ξ σ) Z, H.term Z +
      ∑ μ, ∑ i with i < (σ μ).1, B μ i - ∑ μ, ∑ α, (ξ μ (σ μ).1 (σ μ).2).1.2 α := by
    unfold treeHam successes
    congr!
  rw [TrialChanges.ham, sum_congr rfl fun μ _ => e μ, sum_sub_distrib, sum_sub_distrib, e₁, sum_kept h σ,
    Fintype.sum_prod_type]
  abel

end Tree

end TrialTree

/-! ### The main results -/

section Main
variable {L : ℕ} [NeZero L] {q ρ₀ : ℕ} {b cap β ε B₀ : ℝ} {H : Interaction L q ρ₀ b} {D₂ K₁ r₁ : ℕ}

open TrialTree in
/-- **The tree of trials over all main marks**, Sections 14.2 and 15.4. The hypothesis on one trial holds at
every first ring, with common bounds: fields of norm at most `cap`, failure operators of norm at most `β`, and
the relative error `ε`. There are `card M` marks with `Nt` trials each, every first ring has radius at least
`r₁` and at most `K₁` marks on a face, and the far operators have norm at most `B₀`. Then there are failure
operators `B μ i` such that the following holds.

1. There are finitely many complete assignments `τ x` with weights `w x ≥ 0` such that for ALL far operators
  `X` at once the partition function of `∑ Z ∈ F, H.term Z + X` is the weighted sum of the partition functions
  of `treeHam H F R₁ D₂ B (τ x) + X`, up to the relative error `treeError (card M) Nt ε`.
2. The comparison of pressures passes from the Hamiltonians `treeHam H F R₁ D₂ B τ` for all complete
  assignments `τ` to `∑ Z ∈ F, H.term Z`, with the loss `3 treeError (card M) Nt ε`. -/
theorem exists_tree {M : Type*} [Fintype M] [DecidableEq M] {Nt : ℕ} {F : Finset (Finset (Site L))}
    {W Y : Finset (Site L)} {R₁ : M → Fin Nt → RingData L} (h : TreeSetting ρ₀ F W Y R₁ D₂)
    (trial : ∀ μ i, (R₁ μ i).HasTrial H D₂ cap β ε) (hr : ∀ μ i, r₁ ≤ (R₁ μ i).r)
    (hK : ∀ μ i, (R₁ μ i).K ≤ K₁) (hcap : 0 ≤ cap) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12)
    (hM : 2 * (#W * b) + Fintype.card M * (Nt * β + 4 * K₁ * cap) + B₀ ≤ Real.exp r₁)
    (hs : 3 * treeError (Fintype.card M) Nt ε ≤ 1) :
    ∃ B : M → Fin Nt → Op (Site L) q,
      (∀ μ i, (B μ i).IsHermitian ∧ SupportedOn
        ({p | (R₁ μ i).r + D₂ < (R₁ μ i).rho p ∧ (R₁ μ i).rho p ≤ 2 * (R₁ μ i).r} : Finset (Site L)) (B μ i) ∧
        ‖B μ i‖ ≤ β) ∧
      (∃ (N : ℕ) (w : Fin N → ℝ) (τ : Fin N → Successes R₁ q cap), (∀ x, 0 ≤ w x) ∧
        ∀ X : Op (Site L) q, X.IsHermitian → SupportedOn Y X → ‖X‖ ≤ B₀ →
          |∑ x, w x * Real.exp (Reg.pressure (treeHam H F R₁ D₂ B (τ x) + X)) -
              Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X))| ≤
            treeError (Fintype.card M) Nt ε * Real.exp (Reg.pressure (∑ Z ∈ F, H.term Z + X))) ∧
      PressureComparison Y (∑ Z ∈ F, H.term Z) (fun τ : Successes R₁ q cap => treeHam H F R₁ D₂ B τ) B₀
        (3 * treeError (Fintype.card M) Nt ε) := by
  -- lists of successes with a common length
  choose N₀ hN₀ using fun μ i => exists_padded (trial μ i)
  obtain ⟨n, hn⟩ : ∃ n, ∀ μ i, N₀ μ i ≤ n :=
    ⟨univ.sup fun x : M × Fin Nt => N₀ x.1 x.2, fun μ i =>
      le_sup (f := fun x : M × Fin Nt => N₀ x.1 x.2) (mem_univ (μ, i))⟩
  choose a ξ B cf ht using fun μ i => hN₀ μ i n (hn μ i)
  have hA : ∀ μ i, (Fintype.card (R₁ μ i).Arc : ℝ) ≤ 4 * K₁ := fun μ i => by
    rw [(R₁ μ i).card_arc]
    exact_mod_cast Nat.mul_le_mul_left 4 (hK μ i)
  have est := fun (X : Op (Site L) q) (hX : X.IsHermitian) (sX : SupportedOn Y X) (nX : ‖X‖ ≤ B₀) =>
    trialEstimates h hcap hβ ht hA
      (fun μ i => hM.trans (Real.exp_le_exp.mpr (by exact_mod_cast hr μ i))) hX sX nX
  have ha : ∀ μ i j, 0 ≤ a μ i j := fun μ i => (ht μ i).nonneg
  have hf : ∀ μ i, 0 ≤ Real.exp (cf μ i) := fun μ i => (Real.exp_pos _).le
  have hs₂ : treeError (Fintype.card M) Nt ε ≤ 2 := by
    have := treeError_nonneg (Fintype.card M) Nt hε
    linarith
  refine ⟨B, fun μ i => ⟨(ht μ i).herm, (ht μ i).supp, (ht μ i).norm_le⟩, ?_, ?_⟩
  · let e := Fintype.equivFin (M → Fin Nt × Fin n)
    refine ⟨_, fun x => trialCoeff a (fun μ i => Real.exp (cf μ i)) (e.symm x),
      fun x => successes ξ (e.symm x), fun x => trialCoeff_nonneg ha hf _, fun X hX sX nX => ?_⟩
    have h₁ := abs_sum_sub_le (est X hX sX nX) ha hf hε hε' hs₂
    simp only [ham_done h, TrialChanges.ham_start] at h₁
    rwa [e.symm.sum_comp fun σ => trialCoeff a (fun μ i => Real.exp (cf μ i)) σ *
      Real.exp (Reg.pressure (treeHam H F R₁ D₂ B (successes ξ σ) + X))]
  · intro B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η hη
    have h₃ := log_ge (est B₁ h₁ s₁ n₁) (est B₂ h₂ s₂ n₂) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
      ha hf hε hε' hs (η := η) fun σ => by
        rw [Real.log_exp, Real.log_exp, ham_done h, ham_done h]
        exact hη _
    rwa [Real.log_exp, Real.log_exp, TrialChanges.ham_start, TrialChanges.ham_start] at h₃

end Main

/-! ### The two rings of Section 15.4 -/

namespace TwoRings
variable {L ρ₀ : ℕ} [NeZero L] {G : Scales L ρ₀} (T : TwoRings G) {q : ℕ} {b cap β ε B₀ : ℝ}

/-- **The trials of the two rings.** The centers of the first squares are the candidates of `T.centerLine`,
with the spacing `V ≥ 10^5 r₁`. All terms near a first ring lie in the disk, and the far operators act outside
of `T.S.deep`. -/
theorem treeSetting :
    TreeSetting ρ₀ {Z | Z.Nonempty ∧ Z ⊆ T.S.disk} T.S.disk (T.S.disk \ T.S.deep) T.first T.D₂ := by
  have h₀ := T.lengths
  have hD : 10 * T.r₁ ≤ T.S.D := by
    have h₁ := T.S.scale_D
    have h₂ := T.S.scale_D₁
    omega
  have hr : ∀ μ i, (T.first μ i).r = T.r₁ := fun _ _ => rfl
  -- the distances from the center of the disk and from the center of a first square
  have hc : ∀ μ i p, T.S.rho p ≤ T.S.r + (T.first μ i).rho p := fun μ i p => by
    have h₁ : T.S.rho (T.first μ i).c + T.centerLine.dep i = T.S.r - T.r₁ :=
      RingData.rho_ctr (R := T.centerLine) μ i
    have h₂ : T.S.rho p ≤ T.S.rho (T.first μ i).c + (T.first μ i).rho p := T.S.rho_le_add p (T.first μ i).c
    omega
  refine ⟨fun Z hZ => (mem_filter_univ Z).mp hZ, fun _ _ => T.S.range_eq.ge, fun μ i => ?_,
    fun μ i Z hZ => ?_, fun μ i ν j h => ?_, fun μ i p hp => ?_⟩
  · rw [hr]; omega
  · have h₁ := TrialTree.subset_region (R := T.first μ i) T.S.range_eq.ge hZ
    obtain ⟨-, p, hp, -⟩ := RingData.mem_nearTerms.mp hZ
    refine (mem_filter_univ Z).mpr ⟨⟨p, hp⟩, fun x hx => DiskData.mem_disk_of_rho_lt ?_⟩
    have h₂ := TrialTree.mem_region.mp (h₁ hx)
    have h₃ := hc μ i x
    rw [hr] at h₂
    omega
  · have h₁ : T.V ≤ supDist (T.first μ i).c (T.first ν j).c := RingData.le_supDist_ctr (R := T.centerLine) h
    rw [hr, hr]
    omega
  · have h₁ := DiskData.le_rho_of_mem_sdiff_deep hp
    have h₂ := hc μ i p
    rw [hr]
    omega

/-- The Hamiltonian after the trials in the two forms, `treeHam` and `TwoRings.ham`. -/
theorem treeHam_eq (H : Interaction L q ρ₀ b) (B : T.S.Mark → Fin T.Nt → Op (Site L) q)
    (τ : T.Success q cap) :
    treeHam H {Z | Z.Nonempty ∧ Z ⊆ T.S.disk} T.first T.D₂ B τ = T.ham τ H B := by
  unfold treeHam ham
  congr 2
  refine sum_congr ?_ fun _ _ => rfl
  ext Z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂⟩
    exact ⟨h₁, fun μ => (h₂ μ).2, fun μ => (h₂ μ).1⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨p, hp, -⟩ := (h₂ (0, ⟨0, T.S.one_le_K⟩)).2
    exact ⟨⟨⟨p, hp⟩, h₁⟩, fun μ => ⟨h₃ μ, h₂ μ⟩⟩

/-- **The tree of trials for the two rings**, Section 15.4. There are operators `B` of the unsuccessful trials
such that the comparison of pressures passes from the Hamiltonians `T.ham τ H B` after all trials to the
Hamiltonian of the disk. There are `4 T.S.K` main marks with `T.Nt` trials each. -/
theorem exists_trials {H : Interaction L q ρ₀ b} (trial : ∀ μ i, (T.first μ i).HasTrial H T.D₂ cap β ε)
    (hcap : 0 ≤ cap) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 12)
    (hM : 2 * (#T.S.disk * b) + 4 * T.S.K * (T.Nt * β + 4 * T.K₁ * cap) + B₀ ≤ Real.exp T.r₁)
    (hs : 3 * treeError (4 * T.S.K) T.Nt ε ≤ 1) :
    ∃ B : T.S.Mark → Fin T.Nt → Op (Site L) q, T.FailureTerms β B ∧
      PressureComparison (T.S.disk \ T.S.deep) (T.S.diskHam H) (fun τ : T.Success q cap => T.ham τ H B) B₀
        (3 * treeError (4 * T.S.K) T.Nt ε) := by
  have hcard : Fintype.card T.S.Mark = 4 * T.S.K := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨B, h₁, -, h₂⟩ := exists_tree T.treeSetting trial (r₁ := T.r₁) (K₁ := T.K₁) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) hcap hβ hε hε' (by rw [hcard]; push_cast; exact hM) (by rw [hcard]; exact hs)
  rw [hcard] at h₂
  have e : (fun τ : T.Success q cap => T.ham τ H B) = fun τ : T.Success q cap =>
      treeHam H {Z | Z.Nonempty ∧ Z ⊆ T.S.disk} T.first T.D₂ B τ := funext fun τ => (T.treeHam_eq H B τ).symm
  refine ⟨B, h₁, ?_⟩
  rw [e]
  exact h₂

end TwoRings

/-- **The trials of the two rings without open hypotheses**: `TwoRings.exists_trials` with the trials of
`exists_first_trial`. The conditions on the first rings are those of Proposition 12. In addition the number
`Nt` of trials at a main mark is at least a multiple of `log r`, where `r` is the radius of the main ring, and
`log r` is at most a small multiple of `r₁^{1/4}`. For far operators of norm at most `r^a` the comparison of
pressures passes from the Hamiltonians after all trials to the Hamiltonian of the disk, with the loss
`r^{-a}`.

The constants `Ch`, `Cw` and `κ` depend only on `ρ₀` and `q`, and `C` depends also on the exponents. The
operators of the unsuccessful trials have norm at most `κ (1 + b) r₁`, and the fields of the first rings at
most `r₁^{12 (a + 9)}`. -/
theorem exists_two_ring_trials (ρ₀ q : ℕ) [NeZero q] :
    ∃ (Ch : ℕ) (Cw κ : ℝ), 1 ≤ Ch ∧ 1 ≤ Cw ∧ 0 ≤ κ ∧ ∀ (a k e : ℕ), 2 ≤ a → 1 ≤ e → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} (T : TwoRings G) {v : ℝ},
        G.M = 10000 → T.S.s = G.s →
        C * (1 + b) ≤ Real.log T.S.s → Ch * T.S.s ≤ T.h₁ → T.h₁ ≤ T.S.s ^ 2 →
        Cw * (1 + b) * Real.log T.S.s ≤ T.S.w →
        12 * (ρ₀ + 1) * (1 + b) * T.S.w ≤ v → v ≤ T.S.s →
        (4 * e + 4) * Real.log T.S.s * Real.exp ((trialCost e + 1) * v) ≤ T.N₁ →
        T.N₁ ≤ Real.exp ((trialCost e + 2) * v) →
        4 * (T.K₁ : ℝ) ≤ Real.log T.S.s ^ k → Real.log T.r₁ ≤ Real.log T.S.s ^ 4 →
        (4 * (a : ℝ) + 8) * Real.log T.S.r ≤ T.Nt → C * Real.log T.S.r ≤ (T.r₁ : ℝ) ^ (1 / 4 : ℝ) →
        ∃ B : T.S.Mark → Fin T.Nt → Op (Site L) q, T.FailureTerms (κ * (1 + b) * T.r₁) B ∧
          PressureComparison (T.S.disk \ T.S.deep) (T.S.diskHam H)
            (fun τ : T.Success q ((T.r₁ : ℝ) ^ (12 * (a + 9))) => T.ham τ H B) ((T.S.r : ℝ) ^ a)
            (1 / (T.S.r : ℝ) ^ a) := by
  obtain ⟨Ch, Cw, κ, hCh, hCw, hκ, key⟩ := exists_first_trial ρ₀ q
  refine ⟨Ch, Cw, κ, hCh, hCw, hκ, fun a k e ha he => ?_⟩
  obtain ⟨C₁, hC₁, key⟩ := key a k e ha he
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨C₁ + κ + (12 * a + 120), by linarith, ?_⟩
  intro L _ b H G T v hM hs hlog h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hNt hr
  have hb := Restoration.strength_nonneg H
  have h₀ := T.lengths
  have use : ∀ {u : ℝ}, u ≤ C₁ + κ + (12 * a + 120) → u * (1 + b) ≤ Real.log T.S.s := fun hu =>
    (mul_le_mul_of_nonneg_right hu (by linarith)).trans hlog
  have trial : ∀ μ i, (T.first μ i).HasTrial H T.D₂ ((T.r₁ : ℝ) ^ (12 * (a + 9))) (κ * (1 + b) * T.r₁)
      (Real.exp (-(T.r₁ : ℝ) ^ (1 / 4 : ℝ))) := fun μ i => by
    have h₁₀ := use (u := C₁) (by linarith)
    have h₁₁ : ρ₀ ≤ T.S.r₀ := T.S.range_eq.ge
    have h₁₂ : T.r₁ ≤ 20000 * T.D₂ := by change T.r₁ ≤ 20000 * (T.r₁ / 10 ^ 4); omega
    have h₁₃ : 4 * T.D₂ ≤ T.r₁ := by omega
    have h₁₄ := T.scale_g₁
    apply key H G (T.first μ i) (D := T.D₂) (v := v) <;> assumption
  -- all quantities are at most powers of the radius of the main ring
  have hs1 : (1 : ℝ) ≤ Real.log T.S.s := by
    have := use (u := 1) (by linarith)
    linarith
  have hs0 : 0 < T.S.s := by
    rcases Nat.eq_zero_or_pos T.S.s with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hs1; linarith
    · exact h
  have hlogs : Real.log T.S.s ≤ T.S.s := Real.log_le_self (Nat.cast_nonneg _)
  have hsr₁ : (T.S.s : ℝ) ≤ T.r₁ := by exact_mod_cast (by omega : T.S.s ≤ T.r₁)
  have hr₁r : (T.r₁ : ℝ) ≤ T.S.r := by exact_mod_cast (by omega : T.r₁ ≤ T.S.r)
  have hV : T.Nt ≤ T.Nt * T.V := Nat.le_mul_of_pos_right _ (by omega)
  have hb' : b ≤ Real.log T.S.s := by
    have := use (u := 1) (by linarith)
    linarith
  have hκ' : κ * (1 + b) ≤ Real.log T.S.s := use (by linarith)
  have hκb : 0 ≤ κ * (1 + b) := by positivity
  have hr0 : (0 : ℝ) ≤ T.S.r := Nat.cast_nonneg _
  have hcard : ∀ R : RingData L, 4 * (R.K : ℝ) ≤ 12 * R.r := fun R => by
    have := R.card_arc_le
    rw [R.card_arc] at this
    exact_mod_cast this
  obtain ⟨e₁, e₂, e₃, e₄⟩ := TrialTree.numbers (a := a) (K := T.S.K) (Nt := T.Nt) (K₁ := T.K₁) (r₁ := T.r₁)
    (nD := #T.S.disk) (r := T.S.r) (b := b) (β := κ * (1 + b) * T.r₁) (C := C₁ + κ + (12 * a + 120))
    (by exact_mod_cast (by omega : 1000 ≤ T.S.r)) hb (by linarith) (by exact_mod_cast T.S.card_disk_le)
    T.S.one_le_K (hcard T.S.toRingData) (by exact_mod_cast (by omega : T.Nt ≤ T.S.r)) (by positivity)
    (by rw [sq]; exact mul_le_mul (by linarith) hr₁r (Nat.cast_nonneg _) hr0)
    ((hcard (T.first (0, ⟨0, T.S.one_le_K⟩) ⟨0, by have := T.ten_le_Nt; omega⟩)).trans
      (mul_le_mul_of_nonneg_left hr₁r (by norm_num))) hr₁r (by omega)
    (by linarith) hNt hr rfl
  obtain ⟨B, hB, hP⟩ := T.exists_trials (B₀ := (T.S.r : ℝ) ^ a) trial (by positivity) (by positivity)
    (Real.exp_pos _).le e₁ e₄ (e₂.trans e₃)
  exact ⟨B, hB, hP.mono Subset.rfl le_rfl e₂⟩

/-- **Two comparisons can be combined.** If the comparison passes from all `K ξ` to `K₀`, and for every `ξ`
from all `K' ξ'` to `K ξ`, then it passes from all `K' ξ'` to `K₀`, with the sum of the losses. -/
theorem PressureComparison.trans {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Ξ Ξ' : Type*} {Z : Finset V}
    {K₀ : Op V q} {K : Ξ → Op V q} {K' : Ξ' → Op V q} {b c₀ c₁ : ℝ} (h : PressureComparison Z K₀ K b c₀)
    (h' : ∀ ξ, PressureComparison Z (K ξ) K' b c₁) : PressureComparison Z K₀ K' b (c₀ + c₁) :=
  fun B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η hη => by
    have := h B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ (η + c₁) fun ξ => by
      linarith [h' ξ B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η hη]
    linarith

end GibbsDepth
