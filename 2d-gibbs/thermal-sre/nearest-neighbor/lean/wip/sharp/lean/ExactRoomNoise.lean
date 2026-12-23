import GibbsDepth.ExactRepair

/-!
# Exact data of the noise gates (part H2 of the change of scale with circuits)

The noise gates of Lemma 25 after the rounding of the amplitude are `V' K_x V'⁻¹` with a one-site gate `K_x`.
They have exact data `y (1 + r)⁻¹` (`exists_push_pair` with the truncated Neumann series `Qr` as approximate
inverses).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Blocks WordPhase GateBlocks DataRepair

namespace ExactRoom

/-- The cost of the exact data of a noise gate `V' K_x V'⁻¹`. -/
def noiseCost (Cd Kd Cp Kp ρc N J T₀ : ℕ) : ℕ :=
  Cp * ((2 * ρc + 1) ^ 2 + 2 * ((2 * ρc + 1) ^ 2 * N + 1) ^ 2 *
    (Cd * ((2 * ρc + 1) ^ 2 + J + T₀ + 1) ^ Kd + 1 + 1)) ^ Kp

/-- **Exact data of a noise gate.** For the rounded amplitude `V' = lV.map (rnd F T₀ δ₀ (1/2))` with a common
bound (radius `ρc`, `N` gates at a site, costs `c₀ + 1`) and a one-site gate `k` of size at most `t`, the gate
`V' k V'⁻¹` has exact data at any scale `a < 1` above the two scales of `y` and `r`. -/
theorem exists_noise_data (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ Cd Kd Cp Kp : ℕ,
    ∀ {L : ℕ} [NeZero L] {F T₀ J ρc N : ℕ} {δ₀ c₀ t a : ℝ} {lV : List (Gate (Site L) q)}
      {k : Gate (Site L) q} {x : Site L},
      1 ≤ F → 1 ≤ T₀ → 1 ≤ c₀ → synthDepth q 2 ≤ F →
      CommonAmplitude ρc N (c₀ + 1) (lV.map (rnd F T₀ δ₀ (1 / 2))) →
      (∀ g ∈ lV, (∃ B, RndCond F T₀ δ₀ (1 / 2) g B) ∨
        (synthDepth q (#g.supp + 1) ≤ F ∧ g.CostLE c₀)) →
      k.supp = {x} → k.size ≤ t → 0 < t →
      Real.exp (2 * ((((2 * ρc + 1) ^ 2 * N : ℕ) : ℝ) * c₀)) * t ≤ a →
      ((((2 * ρc + 1) ^ 2 * N : ℕ) : ℝ) + 1) * (1 / 2) ^ J *
        Real.exp (2 * ((((2 * ρc + 1) ^ 2 * N : ℕ) : ℝ) * c₀)) ≤ a →
      a < 1 →
      ExactData F (noiseCost Cd Kd Cp Kp ρc N J T₀) a (Gate.push (lV.map (rnd F T₀ δ₀ (1 / 2))) k) := by
  obtain ⟨Cd, Kd, hdata⟩ := exists_pair_data q hq
  obtain ⟨Cp, Kp, -, -, hpush⟩ := exists_push_pair q hq
  refine ⟨Cd, Kd, Cp + 1, Kp, ?_⟩
  intro L _ F T₀ J ρc N δ₀ c₀ t a lV k x hF hT₀ hc₀ hF2 hV hclass hk hks ht hYa hRa ha
  set rd : Gate (Site L) q → Gate (Site L) q := rnd F T₀ δ₀ (1 / 2 : ℝ) with hrd
  set V' := lV.map rd with hV'
  set M : ℕ := (2 * ρc + 1) ^ 2 * N with hM
  -- the one-site gate
  have hk1 : ExOn k.supp F 1 t (k.op - 1) :=
    .of_norm_le hq (k.supp_op.sub (SupportedOn.one _)) (by rw [hk, card_singleton]; exact hF2) le_rfl ht
      ((Gate.norm_op_sub_one_le k).trans hks)
  -- the gates of the rounded amplitude in the cone
  set Td := Cd * ((2 * ρc + 1) ^ 2 + J + T₀ + 1) ^ Kd with hTd
  have hdat : ∀ g' ∈ hit V'.reverse k.supp, 1 ≤ Real.exp c₀ ∧
      ExOn g'.supp F Td (Real.exp c₀) g'.op ∧ ExOn g'.supp F Td (Real.exp c₀) (Qr J g') ∧
      ExOn g'.supp F Td ((1 / 2) ^ J) (g'.op * Qr J g' - 1) := fun g' hg' => by
    have hg'V : g' ∈ V' := List.mem_reverse.mp (mem_of_mem_hit hg')
    have hcard := GateBlocks.card_le_of_diamLE (hV.diam hg'V)
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'V
    obtain ⟨d1, d2, d3⟩ := hdata (J := J) (c₀ := c₀) hF hT₀ hc₀ (hclass g₀ hg₀)
    have hsupp : (rd g₀).supp = g₀.supp := rnd_supp _ _ _ _ g₀
    have hcost : Cd * (#g₀.supp + J + T₀ + 1) ^ Kd ≤ Td := by
      rw [hsupp] at hcard
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    rw [hsupp]
    exact ⟨Real.one_le_exp (by linarith), d1.mono hcost, d2.mono hcost, d3.mono hcost⟩
  obtain ⟨Y, R, hY, hR, hYR⟩ := hpush (α := fun _ => Real.exp c₀) (ε := (1 / 2) ^ J) (Qr J)
    (l := V') (k := k) hF (by positivity) hdat hk1
  -- the counts
  set m := (hit V'.reverse k.supp).length with hm
  have hball : k.supp ⊆ nbhd {x} 0 := by rw [hk, nbhd_zero]
  have hm1 : m ≤ M := by
    have h1 := hV.reverse.length_hit_le (Z := k.supp) hball
    rwa [zero_add] at h1
  have hcone : #(cone V'.reverse k.supp) ≤ (2 * ρc + 1) ^ 2 := by
    have h1 : cone V'.reverse k.supp ⊆ nbhd {x} (0 + ρc) :=
      (hV.cone_reverse_subset _).trans (nbhd_ball hball)
    rw [zero_add] at h1
    exact card_ball_le h1
  have hπ : ((hit V'.reverse k.supp).map fun _ => Real.exp c₀).prod = Real.exp c₀ ^ m := by
    rw [List.map_const', List.prod_replicate]
  rw [hπ] at hY hR
  -- the scales
  have hmr : (m : ℝ) ≤ M := by exact_mod_cast hm1
  have hE : (Real.exp c₀ ^ m) ^ 2 ≤ Real.exp (2 * ((M : ℝ) * c₀)) := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  have hYa' : (Real.exp c₀ ^ m) ^ 2 * t ≤ a := (mul_le_mul_of_nonneg_right hE ht.le).trans hYa
  have hRa' : ((m : ℝ) + 1) * (1 / 2) ^ J * (Real.exp c₀ ^ m) ^ 2 ≤ a := by
    refine le_trans (mul_le_mul ?_ hE (by positivity) (by positivity)) hRa
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the cost
  have hcost : Cp * (#(cone V'.reverse k.supp) + 2 * (m + 1) ^ 2 * (Td + 1 + 1)) ^ Kp + 1 ≤
      noiseCost Cd Kd (Cp + 1) Kp ρc N J T₀ := by
    unfold noiseCost
    rw [← hM, ← hTd, add_mul, one_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add hcone (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hm1 _) _)) le_rfl)) _))
      (Nat.one_le_pow _ _ (by positivity))
  have hR' := (hR.mono_scale hq hF hRa').mono hcost
  exact exactData_of (g := Gate.push V' k) ((hY.mono_scale hq hF hYa').mono hcost) hR' ha
    (hYR (hR'.norm_le.trans_lt ha))

end ExactRoom

end GibbsDepth
