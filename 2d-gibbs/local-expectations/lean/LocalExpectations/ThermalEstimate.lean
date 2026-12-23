import LocalExpectations.BiasBound
import LocalExpectations.Estimator

/-!
# Thermal means from the labels: Theorem 1 from the two propositions

This file puts together Lemma 1 (BiasBound.lean), Eq. (21) (Chain.lean) and the estimator (Estimator.lean).
The hypotheses are Proposition 1, in the form of the comparison (16) at the time `T`, and Proposition 2 at
the level of laws.

* `estimate_thermal_prob_ge`: the estimator of Section 3.3 for any finite system with energy `D` and
  Hermitian jumps `P`, and for any number `μ` with `‖𝒬_T O - μ‖ ≤ a ≤ 5 ε / 32`. For rounded data the number
  `μ` is the thermal mean of the original data (Appendix A).
* `process_thermal_prob_ge`: the same for a process with states, for example a program. Its body consists of
  a draw and of a step of the chain.
* `estimate_relaxTime_prob_ge`, `process_relaxTime_prob_ge`: qubits with the energy `K = β H` and the three
  Pauli matrices at every site. The time `T` is a bound for the time `τ_O(ε / 8)` of Eq. (4), and `μ` is the
  thermal mean.
-/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder ENNReal

namespace LocalExpectations

variable {σ I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype 𝒜] [DecidableEq 𝒜]
  {μ a A B T ε p₀ : ℝ} {M : ℕ} {z₀ : I → 𝒜}

section General
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] {D : Gibbs.Energy ι}
  {P : κ → Gibbs.Op ι} {ℳ : Measurement ι I 𝒜} {O : Gibbs.Op ι}

/-- **Theorem 1 from the two propositions**, for the laws of the results. `ℳ` is a measurement whose
outcomes have positive weights `π`. By the time `T` the observable `O` is within `a ≤ 5 ε / 32` of the
number `μ`. The comparison (16) holds at this time with the constant `A`. The steps of the estimator are
within `1 / (64 M)` of `P_cl`, and the draws at the label `z` are bounded by `B`, with mean within `ε / 8`
of `Tr (σ_z O)`. The first label has a weight of at least `p₀`. If `M ≥ 10⁴ (A (1 + log (1 / p₀)) + B²) /
ε²`, then the result is within `ε` of `μ` with probability at least `59 / 64`. -/
theorem estimate_thermal_prob_ge (hP : ∀ k, (P k).IsHermitian) (hπ : ∀ z, 0 < ℳ.law D z) (hT : 0 ≤ T)
    (hO : ‖O‖ ≤ 1) (hε : 0 < ε)
    (hmix : ‖Gibbs.flow (Gibbs.CKG.generator D P) T O - (μ : ℂ) • 1‖ ≤ a) (ha : a ≤ 5 * ε / 32) (hA : 0 < A)
    (hcomp : ℳ.Comparison D (Gibbs.flow (Gibbs.CKG.generator D P) T) A)
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ ℳ.law D z₀)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    {K : (I → 𝒜) → PMF (I → 𝒜)} {q : (I → 𝒜) → PMF ℝ} (hK : ∀ z, tv (K z) (gibbsLaw hπ z) ≤ 1 / (64 * M))
    (hq : ∀ z, ∀ x ∈ (q z).support, |x| ≤ B)
    (hm : ∀ z, |expect (q z) (fun x => x) - (trace (ℳ.branch D z * O)).re| ≤ ε / 8) :
    59 / 64 ≤ prob (estimate K q M z₀) {x | |x - μ| ≤ ε} :=
  estimate_gibbs_prob_ge hπ (ℳ.sum_law D) hε hA ha
    (fun f hf => ℳ.abs_mean_sq_mul_le D hP hT hO hmix hcomp f hf) h0 hp₀ hM hK hq hm

/-- **Theorem 1 from the two propositions**, for a process whose steps have two parts: the part `Q j` adds a
draw to the partial sum `acc`, and the part `S j` changes the label. See `process_parts_prob_ge`. -/
theorem process_thermal_prob_ge (hP : ∀ k, (P k).IsHermitian) (hπ : ∀ z, 0 < ℳ.law D z) (hT : 0 ≤ T)
    (hO : ‖O‖ ≤ 1) (hε : 0 < ε)
    (hmix : ‖Gibbs.flow (Gibbs.CKG.generator D P) T O - (μ : ℂ) • 1‖ ≤ a) (ha : a ≤ 5 * ε / 32) (hA : 0 < A)
    (hcomp : ℳ.Comparison D (Gibbs.flow (Gibbs.CKG.generator D P) T) A)
    {lab : σ → I → 𝒜} {acc : σ → ℝ} {G H : ℕ → σ → Prop} {Q S : ℕ → σ → PMF σ} {s₀ : σ}
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ ℳ.law D (lab s₀))
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (hQ : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (Q j s).support,
      H j s' ∧ lab s' = lab s ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (Q j s) (fun s' => acc s' - acc s) - timeWeight M j * (trace (ℳ.branch D (lab s) * O)).re| ≤
        timeWeight M j * (ε / 8))
    (hS : ∀ j ≤ M, ∀ s, H j s → ∀ s' ∈ (S j s).support, G (j + 1) s' ∧ acc s' = acc s)
    (hlab : ∀ j < M, ∀ s, H j s → tv ((S j s).map lab) (gibbsLaw hπ (lab s)) ≤ 1 / (64 * M))
    (hs : G 0 s₀) (hacc : acc s₀ = 0) :
    59 / 64 ≤ prob (processLaw (M + 1) (fun j s => (Q j s).bind (S j)) s₀) {s | |acc s - μ| ≤ ε} :=
  process_parts_prob_ge (m := fun z => (trace (ℳ.branch D z * O)).re) hπ (ℳ.sum_law D) hε hA ha
    (fun f hf => ℳ.abs_mean_sq_mul_le D hP hT hO hmix hcomp f hf) h0 hp₀ hM hQ hm hS hlab hs hacc

end General

section Qubits
variable {V : Type*} [Fintype V] [DecidableEq V] {E : GibbsDepth.Op V 2} {hE : E.IsHermitian}
  {ℳ : Measurement (GibbsDepth.Word V 2) I 𝒜} {O : GibbsDepth.Op V 2}

/-- **Theorem 1 from the two propositions**, for qubits with the energy `E = β H` and for the laws of the
results. The number `T` is an upper bound for the time `τ_O(ε / 8)` of Eq. (4). The result of the estimator
is within `ε` of the thermal mean `Tr (ρ O)` with probability at least `59 / 64`. -/
theorem estimate_relaxTime_prob_ge (hπ : ∀ z, 0 < ℳ.law (Gibbs.Energy.ofHermitian E hE) z) (hT : 0 ≤ T)
    (hO : ‖O‖ ≤ 1) (hε : 0 < ε) (hrel : relaxTime E hE O (ε / 8) ≤ ENNReal.ofReal T) (hA : 0 < A)
    (hcomp : ℳ.Comparison (Gibbs.Energy.ofHermitian E hE) (heis E hE T) A)
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ ℳ.law (Gibbs.Energy.ofHermitian E hE) z₀)
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    {K : (I → 𝒜) → PMF (I → 𝒜)} {q : (I → 𝒜) → PMF ℝ} (hK : ∀ z, tv (K z) (gibbsLaw hπ z) ≤ 1 / (64 * M))
    (hq : ∀ z, ∀ x ∈ (q z).support, |x| ≤ B)
    (hm : ∀ z, |expect (q z) (fun x => x) -
      (trace (ℳ.branch (Gibbs.Energy.ofHermitian E hE) z * O)).re| ≤ ε / 8) :
    59 / 64 ≤ prob (estimate K q M z₀) {x | |x - thermalMean E O| ≤ ε} :=
  estimate_thermal_prob_ge (P := pauliAt) BiasBound.pauliAt_isHermitian hπ hT hO hε
    (norm_heis_sub_le_of_relaxTime_le hT hrel) (by linarith) hA hcomp h0 hp₀ hM hK hq hm

/-- **Theorem 1 from the two propositions**, for qubits with the energy `E = β H` and for a process whose
steps have two parts: the part `Q j` adds a draw to the partial sum `acc`, and the part `S j` changes the
label. -/
theorem process_relaxTime_prob_ge (hπ : ∀ z, 0 < ℳ.law (Gibbs.Energy.ofHermitian E hE) z) (hT : 0 ≤ T)
    (hO : ‖O‖ ≤ 1) (hε : 0 < ε) (hrel : relaxTime E hE O (ε / 8) ≤ ENNReal.ofReal T) (hA : 0 < A)
    (hcomp : ℳ.Comparison (Gibbs.Energy.ofHermitian E hE) (heis E hE T) A)
    {lab : σ → I → 𝒜} {acc : σ → ℝ} {G H : ℕ → σ → Prop} {Q S : ℕ → σ → PMF σ} {s₀ : σ}
    (h0 : 0 < p₀) (hp₀ : p₀ ≤ ℳ.law (Gibbs.Energy.ofHermitian E hE) (lab s₀))
    (hM : 10000 * (A * (1 + Real.log (1 / p₀)) + B ^ 2) / ε ^ 2 ≤ M)
    (hQ : ∀ j ≤ M, ∀ s, G j s → ∀ s' ∈ (Q j s).support,
      H j s' ∧ lab s' = lab s ∧ |acc s' - acc s| ≤ timeWeight M j * B)
    (hm : ∀ j ≤ M, ∀ s, G j s →
      |expect (Q j s) (fun s' => acc s' - acc s) -
        timeWeight M j * (trace (ℳ.branch (Gibbs.Energy.ofHermitian E hE) (lab s) * O)).re| ≤
          timeWeight M j * (ε / 8))
    (hS : ∀ j ≤ M, ∀ s, H j s → ∀ s' ∈ (S j s).support, G (j + 1) s' ∧ acc s' = acc s)
    (hlab : ∀ j < M, ∀ s, H j s → tv ((S j s).map lab) (gibbsLaw hπ (lab s)) ≤ 1 / (64 * M))
    (hs : G 0 s₀) (hacc : acc s₀ = 0) :
    59 / 64 ≤ prob (processLaw (M + 1) (fun j s => (Q j s).bind (S j)) s₀)
      {s | |acc s - thermalMean E O| ≤ ε} :=
  process_thermal_prob_ge (P := pauliAt) BiasBound.pauliAt_isHermitian hπ hT hO hε
    (norm_heis_sub_le_of_relaxTime_le hT hrel) (by linarith) hA hcomp h0 hp₀ hM hQ hm hS hlab hs hacc

end Qubits

end LocalExpectations
