import LocalExpectations.InputFamily
import LocalExpectations.LocalRules
import LocalExpectations.Implementation
import GibbsDepth.GibbsEntropy

/-!
# The hypothesis of the theorem on programs

`LocalRules` in LocalRules.lean says how the conditional probabilities of the label and the means in a
branch can be computed locally. This file collects what the programs of Proposition 2 need, for one torus
and in terms of the input digits of InputFamily.lean.

* `InputShape.condProb` and `InputShape.branchMean`: the conditional probability of a digit of the label,
  and the mean of an observable in a branch, as functions of the input.
* `Rules L R k b p Λ η`: a measurement as in Proposition 1 for every Hamiltonian that occurs, the rules for
  the local computations with the accuracy `η`, and the sizes of the circuits.
* `LocalAnalysis R k b`: such rules exist for all tori, precisions and accuracies, with small sizes.
  PropositionTwoProof.lean derives Propositions 1 and 2 for the machine from it.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

namespace InputShape
variable {L R : ℕ} [NeZero L] {b : ℝ} {p : ℕ} (𝒮 : InputShape L R b p)
  (ℳ : HamDigits L R (width b p) → Measurement (Word (Site L) 2) (Fin 𝒮.d) (Fin 2))

/-- The weights of the labels, for the Hamiltonian in the input. -/
def weights (x : 𝒮.bits.Cfg) : (Fin 𝒮.d → Fin 2) → ℝ :=
  (ℳ (𝒮.digits x)).law (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _))

/-- The conditional probability that the digit `f` of the label is one, given the other digits in the input.
-/
def condProb (f : Fin 𝒮.d) (x : 𝒮.bits.Cfg) : ℝ := heatBath (𝒮.weights ℳ x) f (𝒮.label x) 1

/-- The mean of an observable in the branch with the label in the input. -/
def branchMean (x : 𝒮.bits.Cfg) (O : Op (Site L) 2) : ℂ :=
  trace ((ℳ (𝒮.digits x)).branch (gibbsEnergy (𝒮.ham.H x).energy (energy_isHermitian _)) (𝒮.label x) * O)

end InputShape

/-- **What the analysis delivers** for one torus, for the precision `p` of the input and for the accuracy
`η`: a measurement as in Proposition 1 for every Hamiltonian that occurs, and rules for the local
computations. The conditional probability and the means belong to the branch with the label in the input. -/
structure Rules (L R k : ℕ) [NeZero L] (b : ℝ) (p : ℕ) (Λ η : ℝ) extends InputShape L R b p where
  d_pos : 0 < d
  /-- The measurement. It depends on the digits of the Hamiltonian, but not on the label. -/
  measurement : HamDigits L R (width b p) → Measurement (Word (Site L) 2) (Fin d) (Fin 2)
  good : ∀ x ∈ toInputShape.valid,
    GoodMeasurement (toInputShape.ham.H x) Λ (measurement (toInputShape.digits x))
  /-- Queries are possible for sets of diameter at most `D`. -/
  D : ℕ
  ρ : ℕ
  m : ℕ
  N : ℕ
  A : ℝ
  P : ℝ
  rules : LocalRules toInputShape.bits toInputShape.valid d k D ρ m N A P η
      (toInputShape.condProb measurement)
    (toInputShape.branchMean measurement)
  /-- The sizes in the circuits, see `LocalSizes`: the numbers of table bits and of low digits in a patch, the
  number of low digits that matter together, and so on. The circuits have an error of at most `2^{-q}`. -/
  tableBits : ℕ
  lowDigits : ℕ
  order : ℕ
  l : ℕ
  ϱ : ℕ
  q : ℕ
  sizes : LocalSizes toInputShape.bits ρ A P m N tableBits lowDigits order l ϱ (q + 7)
  accuracy : 1 / 2 ^ q ≤ η

namespace Rules
variable {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ η : ℝ} (𝓡 : Rules L R k b p Λ η)

/-- The number of gates for one local computation. -/
def cost : ℕ := localCost 𝓡.m 𝓡.N 𝓡.tableBits 𝓡.lowDigits 𝓡.order 𝓡.l 2 𝓡.q

/-- The number of digits after the point in the results of the local computations. -/
def prec : ℕ := localDigits 𝓡.order 𝓡.l 2 𝓡.q

theorem prec_le_cost : 500 * (𝓡.prec + 4) ≤ 𝓡.cost :=
  (Nat.le_add_left _ _).trans (TableCircuits.add_le_localCost 𝓡.m 𝓡.N 𝓡.tableBits 𝓡.lowDigits 𝓡.order 𝓡.l 2
  𝓡.q)

theorem q_le_prec : 𝓡.q ≤ 𝓡.prec := by rw [prec, localDigits]; omega

include 𝓡 in
theorem eta_pos : 0 < η := lt_of_lt_of_le (by positivity) 𝓡.accuracy

instance : Nonempty (Fin 𝓡.d) := ⟨⟨0, 𝓡.d_pos⟩⟩

variable {𝓡} {x : 𝓡.bits.Cfg}

theorem weights_pos (hx : x ∈ 𝓡.valid) (z : Fin 𝓡.d → Fin 2) : 0 < 𝓡.weights 𝓡.measurement x z :=
  (𝓡.good x hx).law_pos z

theorem condProb_nonneg (hx : x ∈ 𝓡.valid) (f : Fin 𝓡.d) : 0 ≤ 𝓡.condProb 𝓡.measurement f x :=
  heatBath_nonneg (weights_pos hx) _ _ _

theorem condProb_le_one (hx : x ∈ 𝓡.valid) (f : Fin 𝓡.d) : 𝓡.condProb 𝓡.measurement f x ≤ 1 := by
  rw [← sum_heatBath (weights_pos hx) f (𝓡.label x)]
  exact single_le_sum (f := fun a => heatBath (𝓡.weights 𝓡.measurement x) f (𝓡.label x) a)
    (fun a _ => heatBath_nonneg (weights_pos hx) _ _ _) (mem_univ 1)

theorem mean_one (hx : x ∈ 𝓡.valid) : 𝓡.branchMean 𝓡.measurement x 1 = 1 := by
  rw [InputShape.branchMean, Matrix.mul_one]
  exact Measurement.trace_branch _ _ (weights_pos hx _)

theorem norm_mean_le (hx : x ∈ 𝓡.valid) (O : Op (Site L) 2) : ‖𝓡.branchMean 𝓡.measurement x O‖ ≤ ‖O‖ :=
  GibbsEntropy.norm_trace_mul_le (Measurement.branch_posSemidef _ _ _)
    (Measurement.trace_branch _ _ (weights_pos hx _)) O

theorem mean_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (O : ι → Op (Site L) 2) :
    𝓡.branchMean 𝓡.measurement x (∑ i ∈ s, c i • O i) = ∑ i ∈ s, c i * 𝓡.branchMean 𝓡.measurement x (O i) :=
        by
  simp only [InputShape.branchMean, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]

end Rules

/-- **The hypothesis of the theorem on programs**: rules for all tori, all precisions and all accuracies,
with numbers that are at most `C (2^p 2 n / η)^ξ` for every `ξ > 0`, apart from the factor `n` in the number
of digits of a label. -/
def LocalAnalysis (R k : ℕ) (b : ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, ∀ (L : ℕ) [NeZero L] (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
    ∃ 𝓡 : Rules L R k b p Λ η,
      (𝓡.d : ℝ) ≤ C * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.cost : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.D + 1 : ℝ) ≤ C * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ

end LocalExpectations
