import GibbsDepth.Statement

/-!
# Section 3: Theorem 1 from the two regimes

`depth_of_regimes` is the proof of Theorem 1 given on page 8 of the paper. Its hypotheses are
Proposition 2, Proposition 3 and the size of the mesh spacing in Theorem 2.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

variable {L q : ℕ} [NeZero L] [NeZero q]

omit [NeZero q] in
theorem wordState_eq_ket {V : Type*} [Fintype V] [DecidableEq V] (w : Word V q) :
    wordState w = ket (Pi.single w 1) := by
  ext i j
  simp only [wordState, ket, vecMulVec_apply, Pi.star_apply, Matrix.single_apply, Pi.single_apply,
    @eq_comm _ i w, @eq_comm _ j w]
  by_cases hi : w = i <;> by_cases hj : w = j <;> simp [hi, hj]

/-- Eq. (24). An exact ensemble with circuits of vector error `δ` prepares the state in trace
distance `δ`, because trace distance is convex and at most the distance between unit vectors. -/
theorem ExactEnsemble.preparable {D : ℕ} {δ ε : ℝ} {ρ : Op (Site L) q}
    (h : ExactEnsemble D δ ρ) (hδ : δ ≤ ε) : Preparable D ε ρ := by
  obtain ⟨n, p, φ, U, hp, hs, hU, hφ, hρ, he⟩ := h
  refine ⟨n, p, U, hp, hs, hU, ?_⟩
  have key : ∀ z, trNorm (ket (φ z) - U z * wordState 0 * (U z)ᴴ) ≤ 2 * δ := by
    intro z
    obtain ⟨θ, hθ, hz⟩ := he z
    have hu : U z ∈ unitary (Op (Site L) q) := by
      obtain ⟨layers, -, hl, hW⟩ := hU z
      rw [hW]
      refine list_prod_mem fun W hWm => ?_
      obtain ⟨gates, -, hg, rfl⟩ := hl W hWm
      refine list_prod_mem fun G hG => ?_
      obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hG
      exact (hg g hgm).2.2
    have h0 : vnorm (Pi.single (0 : Word (Site L) q) (1 : ℂ)) = 1 := by
      simp [vnorm]
    have hψ : vnorm (U z *ᵥ Pi.single 0 1) = 1 := by rw [vnorm_unitary_mulVec hu, h0]
    have hθφ : vnorm (θ • φ z) = 1 := by rw [vnorm_smul, hθ, hφ, one_mul]
    rw [wordState_eq_ket, mul_ket_mul, ← ket_phase hθ (φ z)]
    refine (trNorm_ket_sub_le hθφ hψ).trans ?_
    rw [vnorm_sub_comm]
    linarith
  rw [dtr, hρ, ← sum_sub_distrib]
  have hsum : trNorm (∑ z, ((p z : ℂ) • ket (φ z) - (p z : ℂ) • (U z * wordState 0 * (U z)ᴴ)))
      ≤ ∑ z, p z * (2 * δ) := by
    refine (trNorm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
    rw [← smul_sub, trNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hp z)]
    exact mul_le_mul_of_nonneg_left (key z) (hp z)
  rw [← sum_mul, hs, one_mul] at hsum
  linarith

theorem Preparable.minDepth_le {D : ℕ} {ε : ℝ} {ρ : Op (Site L) q} (h : Preparable D ε ρ) :
    minDepth ε ρ ≤ D :=
  iInf₂_le D h

omit [NeZero q] in
theorem Interaction.strength_nonneg {r₀ : ℕ} {J : ℝ} (H : Interaction L q r₀ J) : 0 ≤ J :=
  (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0)

omit [NeZero L] in
theorem Precision.mono {p p' : ℝ} {ε : ℝ} (h : p ≤ p') (H : Precision p' L ε) :
    Precision p L ε := by
  refine H.trans ?_
  have h1 : (1 : ℝ) ≤ 1 + Real.log (2 + L) := by
    have : 0 ≤ Real.log (2 + (L : ℝ)) := Real.log_nonneg (by have := L.cast_nonneg (α := ℝ); linarith)
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le h1 h)

theorem four_le_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 4 ≤ 2 * (L : ℝ) / ε := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rw [le_div_iff₀ h0]; nlinarith

theorem budget_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 < budget L ε :=
  Real.log_pos (by linarith [four_le_ratio (L := L) h0 h1])

theorem reach_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 ≤ reach L ε := by
  have h := budget_pos (L := L) h0 h1
  exact div_nonneg h.le (Real.log_nonneg (by linarith))

/-- The branch error `e^{-2E}` of Eq. (23) is below the requested trace distance. -/
theorem exp_budget_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Real.exp (-2 * budget L ε) ≤ ε := by
  have hr := four_le_ratio (L := L) h0 h1
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hpos : 0 < 2 * (L : ℝ) / ε := by linarith
  have e : Real.exp (-2 * budget L ε) = (ε / (2 * L)) ^ 2 := by
    rw [show -2 * budget L ε = -(budget L ε) + -(budget L ε) by ring, Real.exp_add, Real.exp_neg,
      budget, Real.exp_log hpos, inv_div, sq]
  rw [e]
  have : ε / (2 * L) ≤ ε := div_le_self h0.le (by linarith)
  have h2 : 0 ≤ ε / (2 * L) := by positivity
  nlinarith

/-- **Proof of Theorem 1 (Section 3.1)** from Propositions 2 and 3 and the cubic mesh of
Theorem 2. -/
theorem depth_of_regimes {r₀ : ℕ} {m : ℝ → ℝ} {a₀ : ℝ} (hm : CubicMesh m)
    (above : AboveThreshold q r₀ m a₀) (below : BelowThreshold q r₀ m a₀) :
    DepthTheorem q r₀ := by
  obtain ⟨Cm, hCm, hmesh⟩ := hm
  obtain ⟨C, p, hC, hp, above⟩ := above
  obtain ⟨C', k, p', hC', hk, hp', below⟩ := below
  refine ⟨max C (|Real.log C'| + k * Cm), max p p', lt_max_of_lt_left hC, lt_max_of_lt_left hp, ?_⟩
  intro L _ J β ε H hβ h0 h1 hprec
  have hJ := H.strength_nonneg
  have hb : 1 ≤ 1 + β * J := by nlinarith [mul_nonneg hβ hJ]
  have hb3 : (1 : ℝ) ≤ (1 + β * J) ^ 3 := one_le_pow₀ hb
  have hR := reach_nonneg (L := L) h0 h1
  -- a depth obeying the bound, in either regime
  obtain ⟨D, hD, hens⟩ : ∃ D : ℕ,
      (D : ℝ) ≤ Real.exp (Real.exp (max C (|Real.log C'| + k * Cm) * (1 + β * J) ^ 3)) +
        max C (|Real.log C'| + k * Cm) * reach L ε ∧
      ExactEnsemble D (Real.exp (-2 * budget L ε)) (H.gibbs β) := by
    rcases le_or_gt (m (1 + β * J) ^ a₀) (Real.log (budget L ε)) with h | h
    · obtain ⟨D, hD, hens⟩ := above L J β ε H hβ h0 h1 (hprec.mono (le_max_left _ _)) h
      refine ⟨D, hD.trans ?_, hens⟩
      have := mul_le_mul_of_nonneg_right (le_max_left C (|Real.log C'| + k * Cm)) hR
      linarith [Real.exp_pos (Real.exp (max C (|Real.log C'| + k * Cm) * (1 + β * J) ^ 3))]
    · obtain ⟨D, hD, hens⟩ := below L J β ε H hβ h0 h1 (hprec.mono (le_max_right _ _)) h
      refine ⟨D, hD.trans ?_, hens⟩
      obtain ⟨hm1, hm2⟩ := hmesh _ hb
      have hpow : m (1 + β * J) ^ k ≤ Real.exp (k * Cm * (1 + β * J) ^ 3) := by
        refine (Real.rpow_le_rpow (by linarith) hm2 hk.le).trans_eq ?_
        rw [← Real.exp_mul]; ring_nf
      have hle : C' * m (1 + β * J) ^ k ≤
          Real.exp (max C (|Real.log C'| + k * Cm) * (1 + β * J) ^ 3) := by
        calc C' * m (1 + β * J) ^ k
            ≤ Real.exp (Real.log C') * Real.exp (k * Cm * (1 + β * J) ^ 3) := by
              rw [Real.exp_log hC']; exact mul_le_mul_of_nonneg_left hpow hC'.le
          _ = Real.exp (Real.log C' + k * Cm * (1 + β * J) ^ 3) := (Real.exp_add _ _).symm
          _ ≤ _ := by
              apply Real.exp_le_exp.mpr
              have h2 : Real.log C' ≤ |Real.log C'| * (1 + β * J) ^ 3 :=
                (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hb3)
              have h3 := mul_le_mul_of_nonneg_right
                (le_max_right C (|Real.log C'| + k * Cm)) (by linarith : (0:ℝ) ≤ (1 + β * J) ^ 3)
              nlinarith
      have hmax : 0 ≤ max C (|Real.log C'| + k * Cm) := (hC.le).trans (le_max_left _ _)
      have := Real.exp_le_exp.mpr hle
      nlinarith [mul_nonneg hmax hR]
  have hprep := hens.preparable (exp_budget_le h0 h1)
  have hle := hprep.minDepth_le
  obtain ⟨D', hD'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top D) hle)
  refine ⟨D', hD'.symm, le_trans ?_ hD⟩
  rw [← hD'] at hle
  exact_mod_cast hle

end GibbsDepth
