import GibbsDepth.PolylogDepth
import GibbsDepth.ThermalBlocks
import GibbsDepth.TwoRingPressure

/-!
# Nearest-neighbor circuits of polylogarithmic depth

`polylog_depth`: for every Hamiltonian with range `r₀` and total strength at most `J` per site on the `L × L`
torus, the Gibbs state at inverse temperature `β` is within trace distance `ε` of a mixture of states prepared
by nearest-neighbor circuits on the spins of the torus alone, with the depth
`exp (exp (C (1 + β J)³)) + C log (2 L / ε) ^ k`, as long as `log (2 L / ε) ≤ L ^ c₀`.

There are no open hypotheses. Theorem 1 of the paper has the sharp power `log (2 L / ε) / log log (2 L / ε)`
in place of `log (2 L / ε) ^ k`, and a weaker condition on `ε`.
-/

noncomputable section

namespace GibbsDepth

/-- Blocks for the steps and for the differences of steps of the thermal list, with polynomial cost. -/
theorem thermalStepBlocks (q r₀ M : ℕ) [NeZero q] (hq : 2 ≤ q) : ThermalStepBlocks q r₀ M := by
  obtain ⟨C, K, h⟩ := exists_thermal_blocks q hq r₀ M
  refine ⟨ThermalBlocks.blockThreshold r₀, ThermalBlocks.genConst, Restoration.tailRate r₀, C, K,
    ThermalBlocks.genConst_pos.le, Restoration.tailRate_pos r₀, ?_⟩
  intro L _ b H G hM hs j T δ hj hδ hδ1 hT Z hZ _
  exact h H G hM hs hj hδ hδ1 hT Z hZ

/-- **An exact ensemble with circuits of polylogarithmic depth** for the Gibbs state. -/
theorem polylog_ensemble (q r₀ : ℕ) [NeZero q] : PolylogEnsembleTheorem q r₀ 3 :=
  polylogEnsemble_of_steps (initialEnsemble_three q r₀) (thermalStepBlocks q r₀ 10000)

/-- **The Gibbs state is a mixture of states of polylogarithmic depth**, with nearest-neighbor gates on the
spins of the torus alone. The temperature enters only through the additive constant
`exp (exp (C (1 + β J)³))`. -/
theorem polylog_depth (q r₀ : ℕ) [NeZero q] : PolylogDepthTheorem q r₀ 3 := (polylog_ensemble q r₀).depth

end GibbsDepth
