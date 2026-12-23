import LocalExpectations.Acceptance
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The estimator, and Theorem 1 from the two propositions (Section 3.3)

This file is about laws of random results. The programs that realize them, and their running times, are not
considered here.

**The estimator.** Start at any label `z₀`. Take `M` steps with approximations `K` of the transition law
`P_cl`. At every visited label `z` take a fresh draw from a law `q z`, whose mean is near
`m z = Tr (σ_z O)`. Return the average of the draws, with weight one half at the two ends of the path. This
is `estimate K q M z₀`.

* `estimate_tail`: the deviation from `μ` is at most the sum of three parts. These are the average of
  `m - μ` over the exact path, the bias of the draws, and the sampling error. The probability of a larger
  deviation is bounded by the tail of the path average, by `M η` for steps within `η` in total variation,
  and by Hoeffding's inequality.
* `estimate_prob_ge`: **the proof of Theorem 1 from the two propositions**. The hypotheses are Eq. (21) for
  the exact path with `a ≤ 5 ε / 32`, steps within `1 / (64 M)`, draws bounded by `B` with bias at most
  `ε / 8`, and `M ≥ 10⁴ (A (1 + log (1 / π(z₀))) + B²) / ε²`. Then the result is within `ε` of `μ` with
  probability at least `59 / 64`.
* `estimate_gibbs_prob_ge`: the same with the conclusion (18) of Lemma 1 as the hypothesis, and with a lower
  bound `p₀` in the place of the weight `π(z₀)`.

**Programs.** A program changes a state, its memory, which contains the label and a partial sum.
* `process_tail`, `process_prob_ge`, `process_gibbs_prob_ge` are the same results for a process with states.
  The hypotheses concern one step from an allowed state: the law of the new label, the largest change of the
  partial sum, and its mean. The draws may depend on the whole state.
* `process_parts_prob_ge`: the form for a program whose body consists of a draw and of a step of the chain.
* `tv_gibbsLaw_le`: a step of `P_cl` from an approximately uniform coordinate and an approximate law of the
  new letter. `tv_updateLaw_heatBathLaw_le`: the acceptance rule gives such a law.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations
open TV

variable {γ σ Ω : Type*}

/-! ### The weights of the times -/

/-- The weight of the time `j ≤ M` in the average over a path with `M` steps: `1 / M`, and half of it at the
two ends. -/
def timeWeight (M j : ℕ) : ℝ := (if j = 0 ∨ j = M then 1 / 2 else 1) / M

section Weights
variable {M : ℕ}

theorem timeWeight_nonneg (M j : ℕ) : 0 ≤ timeWeight M j := by
  rw [timeWeight]
  split_ifs <;> positivity

theorem timeWeight_le (M j : ℕ) : timeWeight M j ≤ 1 / M := by
  rw [timeWeight]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  split_ifs <;> norm_num

/-- The average over a path in terms of the weights of the times. -/
theorem pathAvg_eq_sum (hM : 1 ≤ M) (g : Ω → ℝ) (ζ : Fin (M + 1) → Ω) :
    pathAvg g ζ = ∑ j : Fin (M + 1), timeWeight M j * g (ζ j) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h1 : ∑ j : Fin M, g (ζ j.castSucc) = ∑ j, g (ζ j) - g (ζ (Fin.last M)) := by
    rw [Fin.sum_univ_castSucc (fun j => g (ζ j)), add_sub_cancel_right]
  have h2 : ∑ j : Fin M, g (ζ j.succ) = ∑ j, g (ζ j) - g (ζ 0) := by
    rw [Fin.sum_univ_succ (fun j => g (ζ j)), add_sub_cancel_left]
  have h3 : ∑ j : Fin (M + 1), timeWeight M j * g (ζ j) =
      (∑ j, g (ζ j) - g (ζ 0) / 2 - g (ζ (Fin.last M)) / 2) / M := by
    have h4 (j : Fin (M + 1)) : timeWeight M j * g (ζ j) = (g (ζ j) - (if j = 0 then g (ζ 0) / 2 else 0) -
        if j = Fin.last M then g (ζ (Fin.last M)) / 2 else 0) / M := by
      have e1 : (j : ℕ) = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
      have e2 : (j : ℕ) = M ↔ j = Fin.last M := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
      rw [timeWeight]
      by_cases h0 : j = 0
      · have h5 : ¬ j = Fin.last M := fun h => by
          rw [h0] at h
          have := congrArg Fin.val h
          rw [Fin.val_zero, Fin.val_last] at this
          omega
        rw [if_pos (Or.inl (e1.mpr h0)), if_pos h0, if_neg h5, h0]
        ring
      · by_cases h1 : j = Fin.last M
        · rw [if_pos (Or.inr (e2.mpr h1)), if_neg h0, if_pos h1, h1]
          ring
        · rw [if_neg (not_or.mpr ⟨fun h => h0 (e1.mp h), fun h => h1 (e2.mp h)⟩), if_neg h0, if_neg h1]
          ring
    rw [Finset.sum_congr rfl fun j _ => h4 j, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, Finset.sum_ite_eq' Finset.univ,
      if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
  rw [h3, pathAvg, ← Finset.sum_div, Finset.sum_add_distrib, h1, h2]
  ring

theorem sum_timeWeight (hM : 1 ≤ M) : ∑ j ∈ Finset.range (M + 1), timeWeight M j = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h := pathAvg_eq_sum hM (fun _ : ℕ => (1 : ℝ)) fun _ => 0
  rw [pathAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Finset.sum_range]
  simp only [mul_one] at h
  rw [← h]
  field_simp
  norm_num

theorem sum_sq_timeWeight (hM : 1 ≤ M) (B : ℝ) :
    ∑ j ∈ Finset.range (M + 1), (timeWeight M j * B) ^ 2 ≤ B ^ 2 / M := by
  have h : ∑ j ∈ Finset.range (M + 1), timeWeight M j ^ 2 ≤ 1 / M := by
    calc ∑ j ∈ Finset.range (M + 1), timeWeight M j ^ 2
        ≤ ∑ j ∈ Finset.range (M + 1), 1 / M * timeWeight M j := Finset.sum_le_sum fun j _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (timeWeight_le M j) (timeWeight_nonneg M j)
      _ = 1 / M := by rw [← Finset.mul_sum, sum_timeWeight hM, mul_one]
  calc ∑ j ∈ Finset.range (M + 1), (timeWeight M j * B) ^ 2
      = B ^ 2 * ∑ j ∈ Finset.range (M + 1), timeWeight M j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ B ^ 2 * (1 / M) := mul_le_mul_of_nonneg_left h (sq_nonneg B)
    _ = B ^ 2 / M := by ring

/-- The tail bound for the draws, with the squares of the weights summed. -/
theorem TV.exp_weights_le (hM : 1 ≤ M) {B t : ℝ} (hB : 0 < B) :
    Real.exp (-(t ^ 2 / (2 * ∑ j ∈ Finset.range (M + 1), (timeWeight M j * B) ^ 2))) ≤
      Real.exp (-(M * t ^ 2 / (2 * B ^ 2))) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < ∑ j ∈ Finset.range (M + 1), (timeWeight M j * B) ^ 2 := by
    refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr M.succ_pos⟩
    have : 0 < timeWeight M j := by
      rw [timeWeight]
      split_ifs <;> positivity
    positivity
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := sum_sq_timeWeight hM B
  rw [le_div_iff₀ hM0] at h
  nlinarith [sq_nonneg t]

end Weights

/-! ### The estimator of Section 3.3 -/

/-- **The estimator.** Take `M` steps with the transition laws `K` from the label `z₀`. At every visited
label `z` take a fresh draw from the law `q z`. Return the average of the draws, with half weights at the
two ends. -/
def estimate (K : Ω → PMF Ω) (q : Ω → PMF ℝ) (M : ℕ) (z₀ : Ω) : PMF ℝ :=
  (pathLaw K M z₀).bind fun ζ => (piLaw (M + 1) fun j => q (ζ j)).map fun x => pathAvg (fun t => t) x

/-- The deviation of the estimator from `μ` is at most the sum of three parts: the average `r` of the exact
path, the bias `δ` of the draws, and the sampling error `t`. The steps of the path are within `η` of the
exact ones. -/
theorem estimate_tail {P K : Ω → PMF Ω} {q : Ω → PMF ℝ} {m : Ω → ℝ} {μ B η δ r t : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (z₀ : Ω) (hB : 0 < B) (hK : ∀ z, tv (K z) (P z) ≤ η) (hq : ∀ z, ∀ x ∈ (q z).support, |x| ≤ B)
    (hm : ∀ z, |expect (q z) (fun x => x) - m z| ≤ δ) (ht : 0 ≤ t) :
    prob (estimate K q M z₀) {x | r + δ + t ≤ |x - μ|} ≤
      2 * Real.exp (-(M * t ^ 2 / (2 * B ^ 2))) + M * η +
        prob (pathLaw P M z₀) {ζ | r ≤ |pathAvg (fun z => m z - μ) ζ|} := by
  set bad : Set (Fin (M + 1) → Ω) := {ζ | r ≤ |pathAvg (fun z => m z - μ) ζ|} with hbad
  -- the sampling error for a given path
  have h1 (ζ : Fin (M + 1) → Ω) : prob ((piLaw (M + 1) fun j => q (ζ j)).map fun x => pathAvg (fun t => t) x)
      {x | r + δ + t ≤ |x - μ|} ≤
        2 * Real.exp (-(M * t ^ 2 / (2 * B ^ 2))) + bad.indicator (fun _ => 1) ζ := by
    by_cases hζ : ζ ∈ bad
    · rw [Set.indicator_of_mem hζ]
      linarith [prob_le_one ((piLaw (M + 1) fun j => q (ζ j)).map fun x => pathAvg (fun t => t) x)
        {x | r + δ + t ≤ |x - μ|}, Real.exp_pos (-(M * t ^ 2 / (2 * B ^ 2)))]
    · rw [Set.indicator_of_notMem hζ, add_zero, prob_map]
      have hX : ∀ j : Fin (M + 1), ∀ x ∈ (q (ζ j)).support, |timeWeight M j * x| ≤ timeWeight M j * B :=
        fun j x hx => by
          rw [abs_mul, abs_of_nonneg (timeWeight_nonneg M j)]
          exact mul_le_mul_of_nonneg_left (hq _ x hx) (timeWeight_nonneg M j)
      have h2 := hoeffding (p := fun j => q (ζ j)) (X := fun j x => timeWeight M j * x) hX ht
      rw [← Finset.sum_range fun j => (timeWeight M j * B) ^ 2] at h2
      refine le_trans (prob_mono fun x _ hx => ?_)
        (h2.trans (mul_le_mul_of_nonneg_left (exp_weights_le hM hB) zero_le_two))
      -- the three parts
      have h3 : ∑ j : Fin (M + 1), (timeWeight M j * x j - expect (q (ζ j)) fun y => timeWeight M j * y) =
          pathAvg (fun t => t) x - μ - pathAvg (fun z => m z - μ) ζ -
            ∑ j : Fin (M + 1), timeWeight M j * (expect (q (ζ j)) (fun x => x) - m (ζ j)) := by
        rw [pathAvg_sub_const m μ hM ζ, pathAvg_eq_sum hM, pathAvg_eq_sum hM, sub_sub_sub_cancel_right,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [expect_const_mul]
        ring
      have h4 : |∑ j : Fin (M + 1), timeWeight M j * (expect (q (ζ j)) (fun x => x) - m (ζ j))| ≤ δ := by
        calc _ ≤ ∑ j : Fin (M + 1), |timeWeight M j * (expect (q (ζ j)) (fun x => x) - m (ζ j))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (M + 1), timeWeight M j * δ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (timeWeight_nonneg M j)]
              exact mul_le_mul_of_nonneg_left (hm _) (timeWeight_nonneg M j)
          _ = δ := by
              rw [← Finset.sum_mul, ← Finset.sum_range fun j => timeWeight M j, sum_timeWeight hM, one_mul]
      have h5 : |pathAvg (fun z => m z - μ) ζ| < r := not_le.mp hζ
      have hx' : r + δ + t ≤ |pathAvg (fun t => t) x - μ| := hx
      change t ≤ |∑ j : Fin (M + 1), (timeWeight M j * x j - expect (q (ζ j)) fun y => timeWeight M j * y)|
      rw [h3]
      have h6 := abs_sub_abs_le_abs_sub (pathAvg (fun t => t) x - μ) (pathAvg (fun z => m z - μ) ζ +
        ∑ j : Fin (M + 1), timeWeight M j * (expect (q (ζ j)) (fun x => x) - m (ζ j)))
      rw [← sub_sub] at h6
      have h7 := abs_add_le (pathAvg (fun z => m z - μ) ζ)
        (∑ j : Fin (M + 1), timeWeight M j * (expect (q (ζ j)) (fun x => x) - m (ζ j)))
      linarith
  -- the mean over the path
  rw [estimate, prob_bind]
  have hc : ∀ ζ ∈ (pathLaw K M z₀).support, |2 * Real.exp (-(M * t ^ 2 / (2 * B ^ 2)))| ≤ 2 := fun ζ _ => by
    rw [abs_of_pos (by positivity)]
    have : Real.exp (-(M * t ^ 2 / (2 * B ^ 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ M * t ^ 2 / (2 * B ^ 2) := by positivity
      linarith)
    linarith
  have h2 := expect_mono (p := pathLaw K M z₀) (B := 1) (B' := 3) (fun ζ _ => by
      rw [abs_of_nonneg (prob_nonneg _ _)]
      exact prob_le_one _ _) (fun ζ hζ => (abs_add_le _ _).trans (by
        linarith [hc ζ hζ, abs_indicator_le bad ζ])) fun ζ _ => h1 ζ
  rw [expect_add hc fun ζ _ => abs_indicator_le bad ζ, expect_const, ← prob_eq_expect] at h2
  have h3 := (prob_le_add_tv (pathLaw K M z₀) (pathLaw P M z₀) bad).trans
    (add_le_add_right (tv_pathLaw_le hK M z₀) _)
  linarith

/-! ### The estimator as a process -/

/-- **The estimator as a process**, for example as a program that changes its memory. The state `s` holds a
label `lab s` and a partial sum `acc s`. The steps `j ≤ M` start from states with the property `G j`. In the
step `j` the partial sum changes by at most `w_j B`, and in the mean by `w_j m (lab s)` up to `w_j δ`, with
the weights `w_j = timeWeight M j`. For `j < M` the new label has the transition law `P` up to `η` in total
variation. The draws may depend on the whole state, and on the next label. The final sum obeys the same
bound as in `estimate_tail`. -/
theorem process_tail {lab : σ → Ω} {acc : σ → ℝ} {G : ℕ → σ → Prop} {K : ℕ → σ → PMF σ} {P : Ω → PMF Ω}
    {m : Ω → ℝ} {μ B η δ r t : ℝ} {M : ℕ} {s₀ : σ} (hM : 1 ≤ M) (hB : 0 < B)
    (hG : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (K j s).support,
      G (j + 1) s' ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hlab : ∀ j < M, ∀ s, G j s → tv ((K j s).map lab) (P (lab s)) ≤ η)
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (K j s) (fun s' => acc s' - acc s) - timeWeight M j * m (lab s)| ≤ timeWeight M j * δ)
    (hs : G 0 s₀) (h0 : acc s₀ = 0) (ht : 0 ≤ t) :
    prob (processLaw (M + 1) K s₀) {s | r + δ + t ≤ |acc s - μ|} ≤
      2 * Real.exp (-(M * t ^ 2 / (2 * B ^ 2))) + M * η +
        prob (pathLaw P M (lab s₀)) {ζ | r ≤ |pathAvg (fun z => m z - μ) ζ|} := by
  set bad : Set (Fin (M + 1) → Ω) := {ζ | r ≤ |pathAvg (fun z => m z - μ) ζ|} with hbad
  -- the sampling error
  have h1 := hoeffding_process (n := M + 1) (K := K) (G := G) (x := fun _ s s' => acc s' - acc s)
    (b := fun j => timeWeight M j * B) (s := s₀) (t := t) (fun j hj s hs => hG j (by omega) s hs) hs ht
  replace h1 := h1.trans (mul_le_mul_of_nonneg_left (exp_weights_le hM hB) zero_le_two)
  -- the labels
  have h2 : prob (processPath (M + 1) K s₀) {ω | (fun j : Fin (M + 1) => lab (ω j.castSucc)) ∈ bad} ≤
      prob (pathLaw P M (lab s₀)) bad + M * η := by
    have h3 := tv_processPath_map_le (n := M) (K := K) (P := fun _ => P) (G := G) (η := fun _ => η)
      (s := s₀) lab (fun j hj s hs => ⟨fun s' hs' => (hG j hj.le s hs s' hs').1, hlab j hj s hs⟩) hs
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pathLaw_eq_processPath, ← processPath_init,
      PMF.map_comp] at h3
    have h4 := (prob_le_add_tv _ _ bad).trans (add_le_add_right h3 _)
    rwa [prob_map] at h4
  rw [← processPath_last, prob_map]
  refine le_trans (prob_mono fun ω hω hx => ?_) ((prob_union_le _ _ _).trans
    (le_trans (add_le_add h1 h2) (le_of_eq (by ring))))
  by_cases hbω : (fun j : Fin (M + 1) => lab (ω j.castSucc)) ∈ bad
  · exact Or.inr hbω
  · refine Or.inl ?_
    have hGω (j : Fin (M + 1)) : G j (ω j.castSucc) :=
      processPath_mem (fun j hj s hs s' hs' => (hG j (by omega) s hs s' hs').1) hs hω j.castSucc
    -- the final sum is the sum of the changes
    have h5 : ∑ j : Fin (M + 1), (acc (ω j.succ) - acc (ω j.castSucc)) = acc (ω (Fin.last (M + 1))) := by
      rw [Finset.sum_sub_distrib, ← add_right_inj (acc (ω 0)), add_sub_assoc',
        ← Fin.sum_univ_succ fun j => acc (ω j), Fin.sum_univ_castSucc fun j => acc (ω j),
        add_sub_cancel_left, processPath_zero hω, h0, zero_add]
    set c : Fin (M + 1) → ℝ := fun j => expect (K j (ω j.castSucc)) fun s' => acc s' - acc (ω j.castSucc)
      with hc
    have h6 : ∑ j : Fin (M + 1), (acc (ω j.succ) - acc (ω j.castSucc) - c j) =
        acc (ω (Fin.last (M + 1))) - μ - pathAvg (fun z => m z - μ) (fun j => lab (ω j.castSucc)) -
          ∑ j : Fin (M + 1), (c j - timeWeight M j * m (lab (ω j.castSucc))) := by
      rw [pathAvg_sub_const m μ hM, pathAvg_eq_sum hM, sub_sub_sub_cancel_right, Finset.sum_sub_distrib, h5,
        Finset.sum_sub_distrib]
      ring
    have h7 : |∑ j : Fin (M + 1), (c j - timeWeight M j * m (lab (ω j.castSucc)))| ≤ δ := by
      calc _ ≤ ∑ j : Fin (M + 1), |c j - timeWeight M j * m (lab (ω j.castSucc))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (M + 1), timeWeight M j * δ := Finset.sum_le_sum fun j _ =>
            hm j (Nat.lt_succ_iff.mp j.isLt) _ (hGω j)
        _ = δ := by
            rw [← Finset.sum_mul, ← Finset.sum_range fun j => timeWeight M j, sum_timeWeight hM, one_mul]
    have h8 : |pathAvg (fun z => m z - μ) fun j : Fin (M + 1) => lab (ω j.castSucc)| < r := not_le.mp hbω
    have hx' : r + δ + t ≤ |acc (ω (Fin.last (M + 1))) - μ| := hx
    change t ≤ |∑ j : Fin (M + 1), (acc (ω j.succ) - acc (ω j.castSucc) - c j)|
    rw [h6]
    have h9 := abs_sub_abs_le_abs_sub (acc (ω (Fin.last (M + 1))) - μ)
      (pathAvg (fun z => m z - μ) (fun j : Fin (M + 1) => lab (ω j.castSucc)) +
        ∑ j : Fin (M + 1), (c j - timeWeight M j * m (lab (ω j.castSucc))))
    rw [← sub_sub] at h9
    have h10 := abs_add_le (pathAvg (fun z => m z - μ) fun j : Fin (M + 1) => lab (ω j.castSucc))
      (∑ j : Fin (M + 1), (c j - timeWeight M j * m (lab (ω j.castSucc))))
    linarith

/-! ### The length of the path -/

/-- The two tail bounds for a path of length `M ≥ 10⁴ (A (1 + log (1 / p₀)) + B²) / ε²`. -/
theorem TV.tails_le {A B ε p₀ M : ℝ} (hε : 0 < ε) (hA : 0 < A) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M) :
    2 * (√p₀)⁻¹ * Real.exp (-(M * (ε / 8) ^ 2) / (32 * A)) ≤ 1 / 32 ∧
      2 * Real.exp (-(M * (ε / 4) ^ 2 / (2 * √(B ^ 2 + A) ^ 2))) ≤ 1 / 32 := by
  set l := Real.log (1 / p₀) with hl
  have hl0 : 0 ≤ l := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hM' : 10000 * (A * (1 + l) + B ^ 2) ≤ M * ε ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hM
  have h64 : Real.exp (-(417 / 100)) ≤ 1 / 64 := by
    have h2 : Real.log 64 ≤ 417 / 100 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [← Real.exp_log (show (0 : ℝ) < 64 by norm_num)]
    exact Real.exp_le_exp.mpr h2
  have hAl : 0 ≤ A * l := by positivity
  constructor
  · have h2 : (√p₀)⁻¹ = Real.exp (l / 2) := by
      rw [hl, one_div, Real.log_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, Real.rpow_def_of_pos h0]
      congr 1
      ring
    have h3 : l / 2 + -(M * (ε / 8) ^ 2) / (32 * A) ≤ -(417 / 100) := by
      have h4 : 417 / 100 + l / 2 ≤ M * (ε / 8) ^ 2 / (32 * A) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg B]
      rw [neg_div]
      linarith
    calc 2 * (√p₀)⁻¹ * Real.exp (-(M * (ε / 8) ^ 2) / (32 * A))
        = 2 * Real.exp (l / 2 + -(M * (ε / 8) ^ 2) / (32 * A)) := by rw [h2, Real.exp_add, mul_assoc]
      _ ≤ 2 * Real.exp (-(417 / 100)) := by gcongr
      _ ≤ 1 / 32 := by linarith
  · have h2 : √(B ^ 2 + A) ^ 2 = B ^ 2 + A := Real.sq_sqrt (by positivity)
    have h3 : 417 / 100 ≤ M * (ε / 4) ^ 2 / (2 * √(B ^ 2 + A) ^ 2) := by
      rw [h2, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg B]
    calc 2 * Real.exp (-(M * (ε / 4) ^ 2 / (2 * √(B ^ 2 + A) ^ 2)))
        ≤ 2 * Real.exp (-(417 / 100)) := by gcongr
      _ ≤ 1 / 32 := by linarith

theorem TV.one_le_length {A B ε p₀ : ℝ} {M : ℕ} (hε : 0 < ε) (hA : 0 < A) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M) : 1 ≤ M := by
  have hl0 : 0 ≤ Real.log (1 / p₀) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have h2 : 0 < 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 := by positivity
  have h3 : (0 : ℝ) < M := h2.trans_le hM
  exact_mod_cast h3

section Main
variable {P K : Ω → PMF Ω} {m : Ω → ℝ} {μ a A B ε p₀ : ℝ} {M : ℕ} {z₀ : Ω}

/-- **The proof of Theorem 1 from the two propositions**, at the level of laws. The path average of `m`
obeys Eq. (21) for the exact chain `P`, with `a ≤ 5 ε / 32` and `p₀ = π(z₀)`. The steps of the estimator are
within `1 / (64 M)` of `P` in total variation. The draws at the label `z` are bounded by `B`, with mean
within `ε / 8` of `m z`. If `M ≥ 10⁴ (A (1 + log (1 / p₀)) + B²) / ε²`, then the result is within `ε` of `μ`
with probability at least `59 / 64`. This leaves room for the preprocessing: `59 / 64 - 1 / 64 > 2 / 3`. -/
theorem estimate_prob_ge {q : Ω → PMF ℝ} (hε : 0 < ε) (hA : 0 < A) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (ha : a ≤ 5 * ε / 32) (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (h21 : ∀ u, 0 ≤ u → prob (pathLaw P M z₀) {ζ | a + u ≤ |pathAvg (fun z => m z - μ) ζ|} ≤
      2 * (√p₀)⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)))
    (hK : ∀ z, tv (K z) (P z) ≤ 1 / (64 * M)) (hq : ∀ z, ∀ x ∈ (q z).support, |x| ≤ B)
    (hm : ∀ z, |expect (q z) (fun x => x) - m z| ≤ ε / 8) :
    59 / 64 ≤ prob (estimate K q M z₀) {x | |x - μ| ≤ ε} := by
  have hM1 := one_le_length hε hA h0 h1 hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  obtain ⟨h2, h3⟩ := tails_le hε hA h0 h1 hM
  have hB' : B ≤ √(B ^ 2 + A) := Real.le_sqrt_of_sq_le (by linarith)
  have h4 := estimate_tail (μ := μ) (r := a + ε / 8) (t := ε / 4) hM1 z₀
    (Real.sqrt_pos.mpr (by positivity)) hK (fun z x hx => (hq z x hx).trans hB') hm (by positivity)
  have h5 := h21 (ε / 8) (by positivity)
  have h6 : (M : ℝ) * (1 / (64 * M)) = 1 / 64 := by field_simp
  have h7 : prob (estimate K q M z₀) {x | |x - μ| ≤ ε}ᶜ ≤ 5 / 64 := by
    refine (prob_mono fun x _ hx => ?_).trans (h4.trans (by linarith))
    have hx' : ε < |x - μ| := not_le.mp hx
    change a + ε / 8 + ε / 8 + ε / 4 ≤ |x - μ|
    linarith
  rw [prob_compl] at h7
  linarith

/-- **The same for a process with states**, see `process_tail`. This is the form for programs. -/
theorem process_prob_ge {lab : σ → Ω} {acc : σ → ℝ} {G : ℕ → σ → Prop} {K : ℕ → σ → PMF σ} {s₀ : σ}
    (hε : 0 < ε) (hA : 0 < A) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (ha : a ≤ 5 * ε / 32) (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (h21 : ∀ u, 0 ≤ u → prob (pathLaw P M (lab s₀)) {ζ | a + u ≤ |pathAvg (fun z => m z - μ) ζ|} ≤
      2 * (√p₀)⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)))
    (hG : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (K j s).support,
      G (j + 1) s' ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hlab : ∀ j < M, ∀ s, G j s → tv ((K j s).map lab) (P (lab s)) ≤ 1 / (64 * M))
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (K j s) (fun s' => acc s' - acc s) - timeWeight M j * m (lab s)| ≤ timeWeight M j * (ε / 8))
    (hs : G 0 s₀) (hacc : acc s₀ = 0) :
    59 / 64 ≤ prob (processLaw (M + 1) K s₀) {s | |acc s - μ| ≤ ε} := by
  have hM1 := one_le_length hε hA h0 h1 hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  obtain ⟨h2, h3⟩ := tails_le hε hA h0 h1 hM
  have hB' : B ≤ √(B ^ 2 + A) := Real.le_sqrt_of_sq_le (by linarith)
  have h4 := process_tail (μ := μ) (r := a + ε / 8) (t := ε / 4) hM1 (Real.sqrt_pos.mpr (by positivity))
    (fun j hj s hs s' hs' => ⟨(hG j hj s hs s' hs').1, (hG j hj s hs s' hs').2.trans
      (mul_le_mul_of_nonneg_left hB' (timeWeight_nonneg M j))⟩) hlab hm hs hacc (by positivity)
  have h5 := h21 (ε / 8) (by positivity)
  have h6 : (M : ℝ) * (1 / (64 * M)) = 1 / 64 := by field_simp
  have h7 : prob (processLaw (M + 1) K s₀) {s | |acc s - μ| ≤ ε}ᶜ ≤ 5 / 64 := by
    refine (prob_mono fun s _ hx => ?_).trans (h4.trans (by linarith))
    have hx' : ε < |acc s - μ| := not_le.mp hx
    change a + ε / 8 + ε / 8 + ε / 4 ≤ |acc s - μ|
    linarith
  rw [prob_compl] at h7
  linarith

end Main

/-! ### The chain on the labels -/

section Gibbs
variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] {π m : (I → 𝒜) → ℝ}
  {μ a A B ε p₀ : ℝ} {M N : ℕ} {z₀ : I → 𝒜}

omit [DecidableEq 𝒜] in
theorem TV.weight_le_one (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (z : I → 𝒜) : π z ≤ 1 := by
  rw [← hπ1]
  exact Finset.single_le_sum (fun z _ => (hπ z).le) (Finset.mem_univ z)

/-- Eq. (21) with a lower bound `p₀` for the weight of the first label. -/
theorem TV.path_tail_le [Nonempty I] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hA : 0 < A)
    (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * (m z - μ)| ≤ a + √(32 * A * dirichlet π f))
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ π z₀) (u : ℝ) (hu : 0 ≤ u) :
    prob (pathLaw (gibbsLaw hπ) M z₀) {ζ | a + u ≤ |pathAvg (fun z => m z - μ) ζ|} ≤
      2 * (√p₀)⁻¹ * Real.exp (-(M * u ^ 2) / (32 * A)) := by
  refine (prob_gibbs_path_le hπ hπ1 hA hg M z₀ hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Real.exp_pos _).le)
  exact inv_anti₀ (Real.sqrt_pos.mpr h0) (Real.sqrt_le_sqrt hp₀)

/-- **Theorem 1 from the two propositions**, for the chain `P_cl` on the labels. The hypothesis `hg` is the
conclusion (18) of Lemma 1 for `g = m - μ`. The number `p₀` is a lower bound for the weight of the first
label. The other hypotheses are Proposition 2 at the level of laws. -/
theorem estimate_gibbs_prob_ge [Nonempty I] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hε : 0 < ε) (hA : 0 < A)
    (ha : a ≤ 5 * ε / 32) (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * (m z - μ)| ≤ a + √(32 * A * dirichlet π f))
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ π z₀)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    {K : (I → 𝒜) → PMF (I → 𝒜)} {q : (I → 𝒜) → PMF ℝ} (hK : ∀ z, tv (K z) (gibbsLaw hπ z) ≤ 1 / (64 * M))
    (hq : ∀ z, ∀ x ∈ (q z).support, |x| ≤ B) (hm : ∀ z, |expect (q z) (fun x => x) - m z| ≤ ε / 8) :
    59 / 64 ≤ prob (estimate K q M z₀) {x | |x - μ| ≤ ε} :=
  estimate_prob_ge hε hA h0 (hp₀.trans (weight_le_one hπ hπ1 z₀)) ha hM
    (path_tail_le hπ hπ1 hA hg h0 hp₀) hK hq hm

/-- **Theorem 1 from the two propositions**, for a process with states whose labels follow the chain `P_cl`.
-/
theorem process_gibbs_prob_ge [Nonempty I] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hε : 0 < ε) (hA : 0 < A)
    (ha : a ≤ 5 * ε / 32) (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * (m z - μ)| ≤ a + √(32 * A * dirichlet π f))
    {lab : σ → I → 𝒜} {acc : σ → ℝ} {G : ℕ → σ → Prop} {K : ℕ → σ → PMF σ} {s₀ : σ}
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ π (lab s₀))
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (hG : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (K j s).support,
      G (j + 1) s' ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hlab : ∀ j < M, ∀ s, G j s → tv ((K j s).map lab) (gibbsLaw hπ (lab s)) ≤ 1 / (64 * M))
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (K j s) (fun s' => acc s' - acc s) - timeWeight M j * m (lab s)| ≤ timeWeight M j * (ε / 8))
    (hs : G 0 s₀) (hacc : acc s₀ = 0) :
    59 / 64 ≤ prob (processLaw (M + 1) K s₀) {s | |acc s - μ| ≤ ε} :=
  process_prob_ge hε hA h0 (hp₀.trans (weight_le_one hπ hπ1 _)) ha hM (path_tail_le hπ hπ1 hA hg h0 hp₀) hG
    hlab hm hs hacc

/-- **Theorem 1 from the two propositions**, for a process whose steps have two parts. In the step `j ≤ M`
the part `Q j` adds a draw to the partial sum `acc` and keeps the label. Then the part `S j` changes the
label and keeps the partial sum. The states before the two parts have the properties `G j` and `H j`. -/
theorem process_parts_prob_ge [Nonempty I] (hπ : ∀ z, 0 < π z) (hπ1 : ∑ z, π z = 1) (hε : 0 < ε) (hA : 0 < A)
    (ha : a ≤ 5 * ε / 32) (hg : ∀ f, (mean π fun z => f z ^ 2) = 1 →
      |mean π fun z => f z ^ 2 * (m z - μ)| ≤ a + √(32 * A * dirichlet π f))
    {lab : σ → I → 𝒜} {acc : σ → ℝ} {G H : ℕ → σ → Prop} {Q S : ℕ → σ → PMF σ} {s₀ : σ}
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ π (lab s₀))
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (hQ : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (Q j s).support,
      H j s' ∧ lab s' = lab s ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (Q j s) (fun s' => acc s' - acc s) - timeWeight M j * m (lab s)| ≤ timeWeight M j * (ε / 8))
    (hS : ∀ j ≤ M, ∀ s, H j s → ∀ s' ∈ (S j s).support, G (j + 1) s' ∧ acc s' = acc s)
    (hlab : ∀ j < M, ∀ s, H j s → tv ((S j s).map lab) (gibbsLaw hπ (lab s)) ≤ 1 / (64 * M))
    (hs : G 0 s₀) (hacc : acc s₀ = 0) :
    59 / 64 ≤ prob (processLaw (M + 1) (fun j s => (Q j s).bind (S j)) s₀) {s | |acc s - μ| ≤ ε} := by
  refine process_gibbs_prob_ge hπ hπ1 hε hA ha hg h0 hp₀ hM (G := G) (fun j hj s hs s' hs' => ?_)
    (fun j hj s hs => ?_) (fun j hj s hs => ?_) hs hacc
  · obtain ⟨t, ht, hs'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs'
    obtain ⟨h1, -, h2⟩ := hQ j hj s hs t ht
    obtain ⟨h3, h4⟩ := hS j hj t h1 s' hs'
    exact ⟨h3, by rwa [h4]⟩
  · rw [PMF.map_bind, ← PMF.bind_const (Q j s) (gibbsLaw hπ (lab s))]
    refine tv_bind_right_le fun t ht => ?_
    obtain ⟨h1, h2, -⟩ := hQ j hj.le s hs t ht
    rw [← h2]
    exact hlab j hj t h1
  · have h1 : expect ((Q j s).bind (S j)) (fun s' => acc s' - acc s) =
        expect (Q j s) fun s' => acc s' - acc s := by
      rw [expect_bind (B := timeWeight M j * B) fun t ht s' hs' => by
        obtain ⟨h1, -, h2⟩ := hQ j hj s hs t ht
        rw [(hS j hj t h1 s' hs').2]
        exact h2]
      refine expect_congr fun t ht => ?_
      rw [expect_congr (Y := fun _ => acc t - acc s) fun s' hs' => by
        rw [(hS j hj t (hQ j hj s hs t ht).1 s' hs').2], expect_const]
    rw [h1]
    exact hm j hj s hs

/-- An approximate step of `P_cl`: the coordinate is chosen with a law within `η₁` of the uniform one, and
the new letter with laws within `η₂` of the conditional ones. -/
theorem tv_gibbsLaw_le [Nonempty I] (hπ : ∀ z, 0 < π z) (z : I → 𝒜) {u : PMF I} {w : I → PMF 𝒜} {η₁ η₂ : ℝ}
    (hu : tv u (PMF.uniformOfFintype I) ≤ η₁) (hw : ∀ i, tv (w i) (heatBathLaw hπ i z) ≤ η₂) :
    tv (u.bind fun i => (w i).map (Function.update z i)) (gibbsLaw hπ z) ≤ η₁ + η₂ :=
  tv_bind_le hu fun i _ => (tv_map_le _ _ _).trans (hw i)

/-- **The acceptance rule for an update**, Section 7.1. The letters `b` are proposed with the weights `w b`,
and the mean of `Y b` times `w b` agrees with a multiple of `π` at the word with the new letter, up to the
relative error `δ`. Then at most `N` attempts give the conditional law of the letter up to `(3 / 4) ^ N +
δ`. -/
theorem tv_updateLaw_heatBathLaw_le (hπ : ∀ z, 0 < π z) (i : I) (z : I → 𝒜) {κ : PMF 𝒜} {D : 𝒜 → PMF γ}
    {Y : 𝒜 → γ → ℝ} {b₀ : 𝒜} {w : 𝒜 → ℝ} {c δ : ℝ}
    (hY : ∀ b, ∀ g ∈ (D b).support, 1 / 2 ≤ Y b g ∧ Y b g ≤ 3 / 2)
    (hκ : ∀ b, (κ b).toReal = w b / ∑ b', w b') (hc : 0 < c) (hδ : δ ≤ 1 / 2)
    (h : ∀ b, |w b * expect (D b) (Y b) - c * π (Function.update z i b)| ≤
      δ * (c * π (Function.update z i b))) :
    tv (updateLaw κ D Y b₀ N) (heatBathLaw hπ i z) ≤ (3 / 4) ^ N + δ := by
  have hpos (b : 𝒜) : 0 < c * π (Function.update z i b) := mul_pos hc (hπ _)
  have hx (b : 𝒜) : 0 < w b * expect (D b) (Y b) := by
    have h1 := (abs_le.mp (h b)).1
    nlinarith [hpos b]
  have hsum : 0 < ∑ b, w b * expect (D b) (Y b) := Finset.sum_pos (fun b _ => hx b) ⟨b₀, Finset.mem_univ b₀⟩
  -- the exact conditional law, given acceptance
  let p : PMF 𝒜 := PMF.ofFintype
    (fun b => ENNReal.ofReal (w b * expect (D b) (Y b) / ∑ b', w b' * expect (D b') (Y b'))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => (div_pos (hx b) hsum).le, ← Finset.sum_div,
        div_self hsum.ne', ENNReal.ofReal_one])
  have hp (b : 𝒜) : (p b).toReal = w b * expect (D b) (Y b) / ∑ b', w b' * expect (D b') (Y b') := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_pos (hx b) hsum).le]
  refine (tv_triangle _ p _).trans (add_le_add (tv_updateLaw_le hY hκ hp) ?_)
  refine tv_le_of_weights hδ hp (fun b => ?_) (fun b => (hpos b).le) h
  rw [heatBathLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (heatBath_nonneg hπ i z b), heatBath,
    ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

end Gibbs

end LocalExpectations
