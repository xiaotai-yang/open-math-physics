import LocalExpectations.TheoremOne
import LocalExpectations.TotalVariation
import LocalExpectations.Chain

/-!
# What Propositions 1 and 2 have to deliver in the machine

`PropositionTwo R k b` is the statement of Propositions 1 and 2 at a fixed temperature, for the machine of
Machine.lean. It is a definition. This file does not prove it. The main loop derives Theorem 1 from it
(`LocalEstimationAt`, TheoremOne.lean).

* `GoodMeasurement H Λ ℳ` is the conclusion of Proposition 1 for a measurement `ℳ` whose outcomes are words
  of `d` binary digits: every weight `π_z` is at least `e^{-Λ n}`, and the comparison (16) holds for all
  times with `A_t = Λ n² (1 + t) log (2 n)`.
* `Implementation` lists three programs and the addresses of their data. `prepare` is the preprocessing.
  `step` is one step of the chain `P_cl`: it redraws a random digit of the label. `query` writes a random
  number whose mean is near `Tr (σ_z O)` for the current label `z`.
* `Implementation.Runs` says that `step` and `query` do this from every memory in a set `valid`, and that
  they stay in this set. The set describes the invariant of the main loop: the tables are correct, and the
  input is unchanged. The label is arbitrary.
* `Implementation.Correct` says that the preprocessing leads to such a memory with probability at least
  `63 / 64`. The input is stored exactly here, with `p` fractional digits. The passage from the rounded
  input of Theorem 1 to an exact input is a part of the main loop (Appendix A).

The programs may use any addresses. The main loop keeps its own numbers above all addresses that these
programs can touch, so nothing has to be assumed about other parts of the memory.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-- **The conclusion of Proposition 1** for one measurement, with `n = L²`: lower bounds for the weights,
and the comparison (16) for all times. -/
structure GoodMeasurement {L R d : ℕ} [NeZero L] {b : ℝ} (H : Interaction L 2 R b) (Λ : ℝ)
    (ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)) : Prop where
  law_ge : ∀ z, Real.exp (-(Λ * (L : ℝ) ^ 2)) ≤ ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)) z
  comparison : ∀ t : ℝ, 0 ≤ t → ℳ.Comparison (gibbsEnergy H.energy (energy_isHermitian H))
    (heis H.energy (energy_isHermitian H) t)
    (Λ * ((L : ℝ) ^ 2) ^ 2 * (1 + t) * Real.log (2 * (L : ℝ) ^ 2))

theorem GoodMeasurement.law_pos {L R d : ℕ} [NeZero L] {b : ℝ} {H : Interaction L 2 R b} {Λ : ℝ}
    {ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)} (h : GoodMeasurement H Λ ℳ) (z : Fin d → Fin 2) :
    0 < ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)) z := (Real.exp_pos _).trans_le (h.law_ge z)

/-- A larger constant is a weaker statement. -/
theorem GoodMeasurement.mono {L R d : ℕ} [NeZero L] {b : ℝ} {H : Interaction L 2 R b} {Λ Λ' : ℝ}
    {ℳ : Measurement (Word (Site L) 2) (Fin d) (Fin 2)} (h : GoodMeasurement H Λ ℳ) (hΛ : Λ ≤ Λ') :
    GoodMeasurement H Λ' ℳ := by
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    nlinarith
  refine ⟨fun z => le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (h.law_ge z), fun t ht f hf => ?_⟩
  · exact mul_le_mul_of_nonneg_right hΛ hL0
  · have h1 : 0 ≤ dirichlet (ℳ.law (gibbsEnergy H.energy (energy_isHermitian H))) f :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => condVar_nonneg h.law_pos {i} f)
    refine (h.comparison t ht f hf).trans (mul_le_mul_of_nonneg_right ?_ h1)
    have hlog : 0 ≤ Real.log (2 * (L : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    gcongr

/-- **The programs of Proposition 2**, and the addresses of their data. -/
structure Implementation (L R k w : ℕ) where
  /-- The number of binary digits of a label. -/
  d : ℕ
  d_pos : 0 < d
  /-- The addresses at which the programs expect the input. -/
  input : Layout L R k w
  /-- The address of every digit of the current label. -/
  label : Fin d → ℕ
  /-- The addresses of the result of a query, the lowest digit first. -/
  result : List ℕ
  /-- The number of fractional digits of the result. -/
  digits : ℕ
  /-- The preprocessing. It specifies the measurement and writes a first label. -/
  prepare : Program
  /-- One step of the chain `P_cl`: a random digit of the label is redrawn. -/
  step : Program
  /-- A random number whose mean is near `Tr (σ_z O)` for the current label `z`. -/
  query : Program

namespace Implementation
variable {L R k w : ℕ} [NeZero L] {b : ℝ} (𝓘 : Implementation L R k w)

instance : Nonempty (Fin 𝓘.d) := ⟨⟨0, 𝓘.d_pos⟩⟩

/-- The label in the memory. -/
def labelOf (m : Mem) : Fin 𝓘.d → Fin 2 := fun i => if m (𝓘.label i) then 1 else 0

/-- The result of a query in the memory. -/
def resultOf (m : Mem) : ℝ := m.fixed 𝓘.digits 𝓘.result

/-- **Proposition 2 (i), (ii)** for the measurement `ℳ` and the observable `O`, from all memories in the set
`valid`. A step gives the transition law `P_cl` on the labels up to `η` in total variation. A query keeps
the label, and the mean of its result is within `η` of `Tr (σ_z O)`. Both programs stay in the set `valid`.
-/
structure Runs (H : Interaction L 2 R b) (O : Op (Site L) 2) {Λ : ℝ}
    {ℳ : Measurement (Word (Site L) 2) (Fin 𝓘.d) (Fin 2)} (hℳ : GoodMeasurement H Λ ℳ) (η : ℝ)
    (valid : Set Mem) : Prop where
  step_mem : ∀ s ∈ valid, ∀ s' ∈ (𝓘.step.law s).support, s' ∈ valid
  step_law : ∀ s ∈ valid, tv ((𝓘.step.law s).map 𝓘.labelOf) (gibbsLaw hℳ.law_pos (𝓘.labelOf s)) ≤ η
  query_mem : ∀ s ∈ valid, ∀ s' ∈ (𝓘.query.law s).support, s' ∈ valid ∧ 𝓘.labelOf s' = 𝓘.labelOf s
  query_mean : ∀ s ∈ valid, |expect (𝓘.query.law s) 𝓘.resultOf -
    (trace (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) (𝓘.labelOf s) * O)).re| ≤ η

/-- **The programs are correct** for all interactions of range `R` with the bound `b`, and for all
observables on `k` sites of norm at most two. The input is stored exactly, with `p` fractional digits. With
probability at least `63 / 64` the preprocessing leads to a memory from which `step` and `query` run as they
should, for a measurement that obeys Proposition 1 with the constant `Λ`. -/
def Correct (p : ℕ) (b Λ η : ℝ) : Prop :=
  ∀ (H : Interaction L 2 R b) (x : Fin k → Site L) (A : Op (Fin k) 2),
    H.term ∅ = 0 → Function.Injective x → A.IsHermitian → ‖A‖ ≤ 2 → ∀ m : Mem, Holds 𝓘.input p 0 H x A m →
      63 / 64 ≤ prob (𝓘.prepare.law m) {s | ∃ (ℳ : Measurement (Word (Site L) 2) (Fin 𝓘.d) (Fin 2))
        (hℳ : GoodMeasurement H Λ ℳ) (valid : Set Mem), 𝓘.Runs H (observable x A) hℳ η valid ∧ s ∈ valid}

end Implementation

/-- **Propositions 1 and 2 at a fixed temperature, for the machine.** The constant `Λ` of Proposition 1
depends on `R`, `k` and `b` only. Let `n = L²`, let `p` be the number of fractional digits of the input, and
let `η` be the accuracy. For every `ξ > 0` there are programs with these running times: at most `C n (2^p 2
n / η)^ξ` for the preprocessing, and at most `C (2^p 2 n / η)^ξ` for a step and for a query. The result of a
query is bounded by a constant, and it has at most `C (2^p 2 n / η)^ξ` digits. -/
def PropositionTwo (R k : ℕ) (b : ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, ∀ (L : ℕ) [NeZero L] (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
    ∃ 𝓘 : Implementation L R k (width b p), 𝓘.Correct p b Λ η ∧
      (𝓘.prepare.cost : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.step.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.query.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓘.result.length : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (2 : ℝ) ^ 𝓘.result.length ≤ C * 2 ^ 𝓘.digits

end LocalExpectations
