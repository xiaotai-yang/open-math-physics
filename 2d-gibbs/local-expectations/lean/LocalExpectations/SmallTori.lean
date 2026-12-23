import LocalExpectations.LocalRules
import LocalExpectations.DigitFlows
import LocalExpectations.LocalMean
import GibbsDepth.Restoration
import GibbsDepth.GibbsEntropy
import GibbsDepth.PressureMove

/-!
# Small tori

On a torus of bounded size no measurement is needed. The label is one digit without effect, and the only branch is
the Gibbs state. Its means are quotients of two functions of the input bits of the whole torus, `Tr (e^{-K} E)` and
`Tr e^{-K}`. This file proves `LocalRules` for this case.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

variable {L : ℕ} [NeZero L]

/-- All sites of a torus are close to each other. -/
theorem diamLE_univ_torus : DiamLE (univ : Finset (Site L)) L := fun x _ y _ => Site.dist_le x y

theorem SmallTori.digitNorm_sum_le {J ι E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] {R : J → ℝ}
    (hR : ∀ j, 1 ≤ R j) (s : Finset ι) (f : ι → (J → Bool) → E) :
    digitNorm R (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, digitNorm R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitNorm_const]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (digitNorm_add_le hR _ _).trans (add_le_add le_rfl ih)

/-- A bounded linear functional does not increase the digit norm by more than its norm. -/
theorem SmallTori.digitNorm_linear_le {J E F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {R : J → ℝ} (hR : ∀ j, 1 ≤ R j) (φ : E →+ F) {C : ℝ} (h : ∀ e, ‖φ e‖ ≤ C * ‖e‖)
    (f : (J → Bool) → E) : digitNorm R (fun y => φ (f y)) ≤ C * digitNorm R f := by
  rw [digitNorm, digitNorm, mul_sum]
  refine sum_le_sum fun T _ => ?_
  have h1 : digitCoeff (fun y => φ (f y)) T = φ (digitCoeff f T) := by
    simp only [digitCoeff, map_sum, map_zsmul]
  rw [h1, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun j _ => zero_le_one.trans (hR j))

variable {𝒳 : Bits L} {R : ℕ} {b ε : ℝ}

theorem norm_term_le_strength (H : Interaction L 2 R b) (hb : 0 ≤ b) (h0 : H.term ∅ = 0) (Z : Finset (Site L)) :
    ‖H.term Z‖ ≤ b := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [h0, norm_zero]; exact hb
  · exact (single_le_sum (f := fun Z => ‖H.term Z‖) (fun _ _ => norm_nonneg _)
      (mem_filter.mpr ⟨mem_univ Z, hi⟩)).trans (H.strength i)

/-- The digit norm of the energy. -/
theorem InputHam.digitNorm_energy_le (Hf : InputHam 𝒳 2 R b ε) (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => (Hf.H (u, y)).energy) ≤ 2 ^ (L ^ 2) * (b + ε) := by
  have hb : 0 ≤ b := (sum_nonneg fun _ _ => norm_nonneg _).trans ((Hf.H (u, fun _ => false)).strength 0)
  have h1 : ∀ Z, digitNorm 𝒳.R (fun y => (Hf.H (u, y)).term Z) ≤ b + ε := fun Z => by
    have e : (fun y => (Hf.H (u, y)).term Z) = fun y => (Hf.H (u, fun _ => false)).term Z +
        ((Hf.H (u, y)).term Z - (Hf.H (u, fun _ => false)).term Z) := by
      funext y; abel
    rw [e]
    refine (digitNorm_add_le 𝒳.one_le_R _ _).trans (add_le_add ?_ (Hf.low Z u))
    rw [digitNorm_const]
    exact norm_term_le_strength _ hb (Hf.empty _) Z
  refine (SmallTori.digitNorm_sum_le 𝒳.one_le_R univ fun Z y => (Hf.H (u, y)).term Z).trans ?_
  refine (sum_le_sum fun Z _ => h1 Z).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
  have h2 : Fintype.card (Site L) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [h2]; push_cast; ring

/-! ### Means in the Gibbs state -/

/-- The function `Tr (e^{-K} E) e^{-c}`, one of the two parts of a thermal mean. -/
def gibbsPart (Hf : InputHam 𝒳 2 R b ε) (E : Op (Site L) 2) (c : ℝ) (x : 𝒳.Cfg) : ℂ :=
  ((Real.exp (-c) : ℝ) : ℂ) * trace (NormedSpace.exp (-(Hf.H x).energy) * E)

theorem norm_trace_le_card (B : Op (Site L) 2) : ‖trace B‖ ≤ 2 ^ (L ^ 2) * ‖B‖ := by
  have h2 : Fintype.card (Word (Site L) 2) = 2 ^ (L ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, sq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_entry_le B i i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, h2, nsmul_eq_mul]; push_cast; ring

theorem InputHam.digitNorm_gibbsPart_le (Hf : InputHam 𝒳 2 R b ε) {E : Op (Site L) 2} (hE : ‖E‖ ≤ 1) (c : ℝ)
    (u : 𝒳.I → Bool) : digitNorm 𝒳.R (fun y => gibbsPart Hf E c (u, y)) ≤
      Real.exp (-c) * (2 ^ (L ^ 2) * Real.exp (2 ^ (L ^ 2) * (b + ε))) := by
  have h1 : digitNorm 𝒳.R (fun y => NormedSpace.exp (-(Hf.H (u, y)).energy)) ≤
      Real.exp (2 ^ (L ^ 2) * (b + ε)) := by
    refine (digitNorm_exp_le 𝒳.one_le_R _).trans (Real.exp_le_exp.mpr ?_)
    rw [digitNorm_neg]
    exact Hf.digitNorm_energy_le u
  have h2 : digitNorm 𝒳.R (fun y => NormedSpace.exp (-(Hf.H (u, y)).energy) * E) ≤
      Real.exp (2 ^ (L ^ 2) * (b + ε)) := by
    refine (digitNorm_mul_le 𝒳.one_le_R _ fun _ => E).trans ?_
    rw [digitNorm_const]
    exact (mul_le_of_le_one_right (digitNorm_nonneg 𝒳.one_le_R) hE).trans h1
  have h3 := SmallTori.digitNorm_linear_le 𝒳.one_le_R (traceAddMonoidHom (Word (Site L) 2) ℂ) (C := 2 ^ (L ^ 2))
    norm_trace_le_card fun y => NormedSpace.exp (-(Hf.H (u, y)).energy) * E
  have h4 := digitNorm_smul (R := 𝒳.R) ((Real.exp (-c) : ℝ) : ℂ) fun y =>
    trace (NormedSpace.exp (-(Hf.H (u, y)).energy) * E)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
  refine (le_of_eq h4).trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The rules -/

theorem trace_gibbs_pos (K : Op (Site L) 2) (hK : K.IsHermitian) :
    trace (NormedSpace.exp (-K)) = ((trace (NormedSpace.exp (-K))).re : ℂ) ∧
      Real.exp (-‖K‖) ≤ (trace (NormedSpace.exp (-K))).re := by
  have hp := posSemidef_exp hK.neg
  refine ⟨Complex.ext rfl (Complex.le_def.mp hp.posSemidef.trace_nonneg).2.symm, ?_⟩
  refine le_trans ?_ (GibbsEntropy.norm_le_trace hp.posSemidef)
  have h1 : NormedSpace.exp K * NormedSpace.exp (-K) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl K).neg_right), add_neg_cancel, NormedSpace.exp_zero]
  have h2 : (1 : ℝ) ≤ Real.exp ‖K‖ * ‖NormedSpace.exp (-K)‖ := by
    have h3 : ‖(1 : Op (Site L) 2)‖ = 1 := norm_one
    rw [← h3, ← h1]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_exp_le_of_banach K) (norm_nonneg _))
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm]
  exact h2

/-- **The rules for small tori.** The only branch is the Gibbs state, and the digit of the label has no effect. -/
theorem localRules_small (Hf : InputHam 𝒳 2 R b ε) (hb : 0 ≤ b) (hε : 0 ≤ ε) (valid : Set 𝒳.Cfg) (k : ℕ) {η : ℝ}
    (hη : 0 ≤ η) :
    LocalRules 𝒳 valid 1 k (k * L) L 1 1
      (Real.exp (2 ^ (L ^ 2) * (b + ε)) * 2 ^ (L ^ 2)) (Real.exp (2 * (2 ^ (L ^ 2) * b)) * 2 ^ (L ^ 2)) η
      (fun _ _ => 1 / 2) fun x O => trace (thermal (Hf.H x).energy * O) := by
  set B : ℝ := 2 ^ (L ^ 2) * b with hB
  set V : ℝ := 2 ^ (L ^ 2) with hV
  have hV1 : 1 ≤ V := one_le_pow₀ (by norm_num)
  have hV0 : 0 < V := by linarith
  have hB0 : 0 ≤ B := by positivity
  -- the energy
  have hK : ∀ x, ‖(Hf.H x).energy‖ ≤ B := fun x => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun Z _ => norm_term_le_strength _ hb (Hf.empty x) Z).trans ?_)
    rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
    have h2 : Fintype.card (Site L) = L ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
    rw [h2, hB]; push_cast; exact le_rfl
  -- the scale for which the traces are at most one
  set c : ℝ := B + Real.log V with hc
  have hec : Real.exp (-c) = Real.exp (-B) * V⁻¹ := by
    rw [hc, neg_add, Real.exp_add, Real.exp_neg (Real.log V), Real.exp_log hV0]
  have hpart1 : ∀ (E : Op (Site L) 2), ‖E‖ ≤ 1 → ∀ x, ‖gibbsPart Hf E c x‖ ≤ 1 := fun E hE x => by
    rw [gibbsPart, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hec]
    have h1 : ‖NormedSpace.exp (-(Hf.H x).energy) * E‖ ≤ Real.exp B := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_)
      refine (norm_exp_le_of_banach _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_neg]; exact hK x
    have h2 := (norm_trace_le_card (NormedSpace.exp (-(Hf.H x).energy) * E)).trans
      (mul_le_mul_of_nonneg_left h1 hV0.le)
    calc _ ≤ Real.exp (-B) * V⁻¹ * (V * Real.exp B) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 := by
        rw [Real.exp_neg]; field_simp
  have hA : Real.exp (-c) * (V * Real.exp (V * (b + ε))) ≤ Real.exp (V * (b + ε)) * V := by
    have h1 : Real.exp (-c) ≤ 1 := by
      rw [hec]
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) (inv_le_one_of_one_le₀ hV1)
    calc _ ≤ 1 * (V * Real.exp (V * (b + ε))) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hA1 : 1 ≤ Real.exp (V * (b + ε)) * V :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hV1
  have hP1 : 1 ≤ Real.exp (2 * B) * V := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hV1
  -- the scalar functions
  let part : ∀ E : Op (Site L) 2, ‖E‖ ≤ 1 → ScalarLetter 𝒳 L (Real.exp (V * (b + ε)) * V) := fun E hE =>
    { fn := gibbsPart Hf E c
      patch := univ
      diam := diamLE_univ_torus
      loc := fun x x' h => by
        have h1 : (Hf.H x).energy = (Hf.H x').energy :=
          sum_congr rfl fun Z _ => Hf.loc Z x x' (h.mono (subset_univ Z))
        rw [gibbsPart, gibbsPart, h1]
      norm_le := hpart1 E hE
      digits := fun u => (Hf.digitNorm_gibbsPart_le hE c u).trans hA }
  have single : ∀ (s : ScalarLetter 𝒳 L (Real.exp (V * (b + ε)) * V)) (a : ℂ), ‖a‖ ≤ Real.exp (2 * B) * V →
      LocalSum 𝒳 L (Real.exp (V * (b + ε)) * V) (Real.exp (2 * B) * V) 1 1 fun x => a * s.fn x := fun s a ha =>
    ⟨fun _ => a, fun _ _ => s, fun _ => ha, fun x => by simp⟩
  let one : ScalarLetter 𝒳 L (Real.exp (V * (b + ε)) * V) :=
    { fn := fun _ => 1
      patch := ∅
      diam := fun x hx => absurd hx (notMem_empty x)
      loc := fun _ _ _ => rfl
      norm_le := fun _ => by simp
      digits := fun u => by rw [digitNorm_const, norm_one]; exact hA1 }
  -- the mean as a quotient
  set a₀ : ℝ := Real.exp (2 * B) * V with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have hmean : ∀ (E : Op (Site L) 2) x, 1 / 4 ≤ ((a₀ : ℂ) * gibbsPart Hf 1 c x).re ∧
      trace (thermal (Hf.H x).energy * E) =
        (a₀ : ℂ) * gibbsPart Hf E c x / ((((a₀ : ℂ) * gibbsPart Hf 1 c x).re : ℝ) : ℂ) := fun E x => by
    obtain ⟨h1, h2⟩ := trace_gibbs_pos (Hf.H x).energy (energy_isHermitian _)
    set t : ℝ := (trace (NormedSpace.exp (-(Hf.H x).energy))).re with ht
    have h3 : Real.exp (-B) ≤ t := (Real.exp_le_exp.mpr (neg_le_neg (hK x))).trans h2
    have ht0 : 0 < t := (Real.exp_pos _).trans_le h3
    have h4 : (a₀ : ℂ) * gibbsPart Hf 1 c x = ((a₀ * (Real.exp (-c) * t) : ℝ) : ℂ) := by
      rw [gibbsPart, Matrix.mul_one, h1]; push_cast; ring
    rw [h4, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · have h5 : a₀ * (Real.exp (-c) * t) = Real.exp B * t := by
        rw [ha₀, hec, show (2 : ℝ) * B = B + B by ring, Real.exp_add, Real.exp_neg]; field_simp
      rw [h5]
      calc (1 / 4 : ℝ) ≤ 1 := by norm_num
        _ = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    · have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have he : ((Real.exp (-c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      have ha' : (a₀ : ℂ) ≠ 0 := by exact_mod_cast ha₀0.ne'
      rw [thermal, h1, Matrix.smul_mul, trace_smul, smul_eq_mul, gibbsPart]
      push_cast
      field_simp
  have ha₀n : ‖(a₀ : ℂ)‖ ≤ Real.exp (2 * B) * V := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha₀0.le]
  refine ⟨fun f => ⟨fun x => (1 / 2 : ℂ) * one.fn x, fun x => (1 : ℂ) * one.fn x, single one _ ?_, single one _ ?_,
    fun x _ => ⟨?_, ?_⟩⟩, fun S _ _ a b' => ⟨fun x => (a₀ : ℂ) * gibbsPart Hf (matrixUnit S a b') c x,
      fun x => (a₀ : ℂ) * gibbsPart Hf 1 c x, single (part _ (norm_matrixUnit_le S a b')) _ ha₀n,
      single (part 1 norm_one.le) _ ha₀n, fun x _ => ⟨(hmean 1 x).1, ?_⟩⟩, fun S T hST hfar a b' x _ => ?_⟩
  · refine le_trans ?_ hP1; norm_num
  · rw [norm_one]; exact hP1
  · change (1 / 4 : ℝ) ≤ ((1 : ℂ) * 1).re
    norm_num
  · change |(1 / 2 : ℝ) - ((1 / 2 : ℂ) * 1).re / ((1 : ℂ) * 1).re| ≤ η
    norm_num
    exact hη
  · rw [← (hmean _ x).2, sub_self, norm_zero]; exact hη
  · -- distant groups do not occur, unless one of them is empty
    have hone : trace (thermal (Hf.H x).energy * matrixUnit ∅ a b') = 1 := by
      obtain ⟨h1, h2⟩ := trace_gibbs_pos (Hf.H x).energy (energy_isHermitian _)
      have ht : trace (NormedSpace.exp (-(Hf.H x).energy)) ≠ 0 := by
        rw [h1]; exact_mod_cast ((Real.exp_pos _).trans_le h2).ne'
      rw [matrixUnit_empty, Matrix.mul_one, thermal, trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rw [empty_union, hone, one_mul, sub_self, norm_zero]; exact hη
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · rw [union_empty, hone, mul_one, sub_self, norm_zero]; exact hη
    exact absurd (hfar s hs t ht) (not_lt.mpr (Nat.mul_le_mul_left k (Site.dist_le s t)))

end LocalExpectations
