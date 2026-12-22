import GibbsDepth.SecondPass

/-!
# The initial ensemble with one ring

This file combines the first pass (`FirstPass.lean`) and the second pass (`SecondPass.lean`) to `MeshPasses`.
With `InitialFromPasses.lean` and `Corollary1.lean` it proves, without open hypotheses:

* `meshPasses`: the two passes of cuts on the mesh.
* `initialEnsemble_four`: Theorem 2 with the exponent `4` instead of `3`, for `q ≥ 2`.
* `block_diameter_four`: Corollary 1 with the exponent `4` instead of `3`: the Gibbs state is a mixture of
  states prepared by a bounded number of layers of block gates of diameter
  `exp (C (1 + β J)⁴) + C √(log (2 L / ε))`.

The exponent `4` comes from the openings of the ring, which are found by direct trials. The paper uses two
rings and gets the exponent `3`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Assembly MeshTransport

/-- **The two passes on the mesh exist**, for spins of dimension `q ≥ 2` and any range `r₀`. -/
theorem meshPasses (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : MeshPasses q r₀ := by
  obtain ⟨K, hKa, hK⟩ := exists_ringComparison r₀ q (a := 9) le_rfl
  obtain ⟨C₁, hC₁, h₁⟩ := exists_firstPass r₀ q hq hK hKa.ge (10000 * (1 * 8)) (δ := 1 / 10 ^ 8)
    (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_secondPass r₀ q hq K (10000 * (1 * 8)) (2 * 3 + 3) (12 * (K.a + 9))
  refine ⟨K, 3, 12 * (K.a + 9) + 6, 1, edgeColors, C₁ + C₂ + 1000, ?_⟩
  intro L _ b H G A hG hM hL hs hA hm ρ hρ
  have hb := WeightedEvolution.strength_nonneg H
  have use : ∀ {C : ℝ}, C ≤ C₁ + C₂ + 1000 → C * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  -- the cells are large
  have hs₀ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have hs₁ : 2000000 ≤ G.s := by
    have h3 : (1000 : ℝ) * (1 + b) ≤ Real.log G.s := use (by linarith)
    have h4 : Real.exp 1000 ≤ G.s := by
      rw [← Real.le_log_iff_exp_le hs₀]; linarith
    have h5 : (2000000 : ℝ) ≤ Real.exp 1000 := by
      have h6 : Real.exp 1000 = Real.exp 500 * Real.exp 500 := by rw [← Real.exp_add]; norm_num
      have h7 : Real.exp 500 = Real.exp 250 * Real.exp 250 := by rw [← Real.exp_add]; norm_num
      have h8 := Real.add_one_le_exp (250 : ℝ)
      have h9 : (251 : ℝ) * 251 ≤ Real.exp 500 := by
        rw [h7]; exact mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le
      rw [h6]
      calc (2000000 : ℝ) ≤ (251 * 251) * (251 * 251) := by norm_num
        _ ≤ _ := mul_le_mul h9 h9 (by norm_num) (Real.exp_pos _).le
    exact_mod_cast h5.trans h4
  obtain ⟨t, -, -, -, ht⟩ := SeamScales.exists_tight_of_lengths K hG hM hL hA (c₁ := 1) (c₂ := 8) le_rfl
    (by norm_num) le_rfl hs₁ (by omega)
  obtain ⟨D, cfg, hD⟩ := h₁ H t hG hM hL ht.h₀_le ht.le_kw (use (by linarith)) hA hm ρ hρ
  exact ⟨D, hD.amp, fun exc ξ => h₂ H t hG hM hL ht (use (by linarith)) hA hm D cfg hD hρ exc ξ⟩

/-- **Theorem 2 with the exponent `4`**, for spins of dimension `q ≥ 2`. -/
theorem initialEnsemble_four (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : InitialEnsemble q r₀ 4 :=
  initialEnsemble_of_passes (meshPasses q r₀ hq)

/-- **Corollary 1 with the exponent `4`**, without open hypotheses. -/
theorem block_diameter_four (q r₀ : ℕ) [NeZero q] : BlockDiameterTheorem q r₀ 4 :=
  blockDiameter_of_passes fun hq => meshPasses q r₀ hq

end GibbsDepth
