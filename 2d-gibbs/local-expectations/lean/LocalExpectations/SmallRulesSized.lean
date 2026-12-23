import GibbsDepth.OrdinaryReference
import LocalExpectations.PitchBounds
import LocalExpectations.SmallRules

/-!
# The rules for small tori, with explicit constants

SmallRules.lean proves the part `L ≤ L₀` of `LocalAnalysis` at a fixed temperature. This file gives the
constant as a function of `L₀` and of the bound `b` of the interaction. It is at most `exp ((L₀ + b + 2)^e)`,
where `e` depends only on the range `R`, on `k` and on `ξ` (`exists_small_rules_sized`).

**The energy.** Only the sets of diameter at most `R` have a term, and the terms that contain a given site
have norms with the sum at most `b`. So the norm of the energy is at most `L² b`, and its digit norm is at
most `L² (b + 2^(ballCard R) ε)`. The bounds in SmallTori.lean are sums over all `2^(L²)` subsets of the
torus. `localRules_of_energy` repeats the proof of `localRules_small` for arbitrary bounds of the energy.

**The numbers.** Let `T = threshold L₀ R b`. This number is larger than all constants that depend on `L₀` and
`b`. The length scale `t` is about the third root of `T³ log Q`, so `t ≥ T`, and one more power of `t` absorbs
all these constants. Then a local computation needs at most `e^(C t² (1 + log t))` gates with an absolute
constant `C` (`exists_sizes`). Since `t³` is at most `16 T³ (log Q + 1)`, this is at most `Q^ξ` times the
exponential of a polynomial in `T` (`cost_absorb`). By `exists_exponent` this polynomial is at most a power of
`L₀ + b + 2`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
namespace SmallRulesSized
open SmallRules AssemblyNumbers

/-! ### The energy of a small torus -/

section Energy
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {R : ℕ} {b ε : ℝ}

theorem card_site : #(univ : Finset (Site L)) = L ^ 2 := by
  rw [card_univ, Fintype.card_prod, ZMod.card, sq]

/-- The energy is at most `b` for every site. -/
theorem norm_energy_le (Hf : InputHam 𝒳 2 R b ε) (x : 𝒳.Cfg) : ‖(Hf.H x).energy‖ ≤ (L : ℝ) ^ 2 * b := by
  have h := OrdinaryReference.norm_energy_le (Hf.empty x) (X := univ) fun Z _ => subset_univ Z
  rw [card_site] at h
  push_cast at h
  linarith

open scoped Classical in
/-- The number of sets of diameter at most `R`, without the empty set. -/
theorem card_patches_le (L R : ℕ) [NeZero L] :
    #{Z : Finset (Site L) | Z.Nonempty ∧ DiamLE Z R} ≤ L ^ 2 * 2 ^ ballCard R := by
  have h : ({Z : Finset (Site L) | Z.Nonempty ∧ DiamLE Z R} : Finset (Finset (Site L))) ⊆
      univ.biUnion fun x : Site L => {Z : Finset (Site L) | x ∈ Z ∧ DiamLE Z R} := fun Z hZ => by
    obtain ⟨⟨x, hx⟩, hd⟩ := (mem_filter_univ _).mp hZ
    exact mem_biUnion.mpr ⟨x, mem_univ x, (mem_filter_univ _).mpr ⟨hx, hd⟩⟩
  refine (card_le_card h).trans
    ((card_biUnion_le_card_mul _ _ _ fun x _ => Rounding.card_sets_le R x).trans ?_)
  rw [card_site]

/-- **The digit norm of the energy.** Only the sets of diameter at most `R` have a term, so the bound grows
like the number of sites. -/
theorem digitNorm_energy_le (Hf : InputHam 𝒳 2 R b ε) (hε : 0 ≤ ε) (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => (Hf.H (u, y)).energy) ≤ (L : ℝ) ^ 2 * (b + 2 ^ ballCard R * ε) := by
  classical
  set o : 𝒳.J → Bool := fun _ => false with ho
  have e : (fun y => (Hf.H (u, y)).energy) = fun y => (Hf.H (u, o)).energy +
      ∑ Z, ((Hf.H (u, y)).term Z - (Hf.H (u, o)).term Z) := by
    funext y
    rw [sum_sub_distrib, Interaction.energy, Interaction.energy]
    abel
  rw [e]
  refine (digitNorm_add_le 𝒳.one_le_R _ _).trans ?_
  rw [digitNorm_const]
  have h1 : ∀ Z, digitNorm 𝒳.R (fun y => (Hf.H (u, y)).term Z - (Hf.H (u, o)).term Z) ≤
      if Z.Nonempty ∧ DiamLE Z R then ε else 0 := fun Z => by
    split_ifs with hZ
    · exact Hf.low Z u
    · have h2 : ∀ x, (Hf.H x).term Z = 0 := fun x => by
        by_contra h0
        refine hZ ⟨?_, (Hf.H x).range Z h0⟩
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact h0 (Hf.empty x)
      simp only [h2, sub_self]
      rw [digitNorm_const, norm_zero]
  have h2 : ∑ Z : Finset (Site L), (if Z.Nonempty ∧ DiamLE Z R then ε else 0) ≤
      (L : ℝ) ^ 2 * 2 ^ ballCard R * ε := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hε
    exact_mod_cast card_patches_le L R
  have h3 := (SmallTori.digitNorm_sum_le 𝒳.one_le_R univ fun Z y =>
    (Hf.H (u, y)).term Z - (Hf.H (u, o)).term Z).trans ((sum_le_sum fun Z _ => h1 Z).trans h2)
  calc _ ≤ (L : ℝ) ^ 2 * b + (L : ℝ) ^ 2 * 2 ^ ballCard R * ε := add_le_add (norm_energy_le Hf _) h3
    _ = _ := by ring

theorem digitNorm_gibbsPart_le (Hf : InputHam 𝒳 2 R b ε) {E : Op (Site L) 2} (hE : ‖E‖ ≤ 1) (c : ℝ) {D : ℝ}
    {u : 𝒳.I → Bool} (hD : digitNorm 𝒳.R (fun y => (Hf.H (u, y)).energy) ≤ D) :
    digitNorm 𝒳.R (fun y => gibbsPart Hf E c (u, y)) ≤ Real.exp (-c) * (2 ^ (L ^ 2) * Real.exp D) := by
  have h1 : digitNorm 𝒳.R (fun y => NormedSpace.exp (-(Hf.H (u, y)).energy)) ≤ Real.exp D := by
    refine (digitNorm_exp_le 𝒳.one_le_R _).trans (Real.exp_le_exp.mpr ?_)
    rw [digitNorm_neg]
    exact hD
  have h2 : digitNorm 𝒳.R (fun y => NormedSpace.exp (-(Hf.H (u, y)).energy) * E) ≤ Real.exp D := by
    refine (digitNorm_mul_le 𝒳.one_le_R _ fun _ => E).trans ?_
    rw [digitNorm_const]
    exact (mul_le_of_le_one_right (digitNorm_nonneg 𝒳.one_le_R) hE).trans h1
  have h3 := SmallTori.digitNorm_linear_le 𝒳.one_le_R (traceAddMonoidHom (Word (Site L) 2) ℂ)
    (C := 2 ^ (L ^ 2)) norm_trace_le_card fun y => NormedSpace.exp (-(Hf.H (u, y)).energy) * E
  have h4 := digitNorm_smul (R := 𝒳.R) ((Real.exp (-c) : ℝ) : ℂ) fun y =>
    trace (NormedSpace.exp (-(Hf.H (u, y)).energy) * E)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
  refine (le_of_eq h4).trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The means of the Gibbs state as quotients, on the scale `c` for which both parts are at most one. -/
theorem gibbs_quotient (Hf : InputHam 𝒳 2 R b ε) {B c a₀ : ℝ} (hB : ∀ x, ‖(Hf.H x).energy‖ ≤ B)
    (hc : c = B + Real.log (2 ^ (L ^ 2))) (ha₀ : a₀ = Real.exp (2 * B) * 2 ^ (L ^ 2)) (x : 𝒳.Cfg) :
    (∀ E : Op (Site L) 2, ‖E‖ ≤ 1 → ‖gibbsPart Hf E c x‖ ≤ 1) ∧
      1 / 4 ≤ ((a₀ : ℂ) * gibbsPart Hf 1 c x).re ∧
      ∀ E : Op (Site L) 2, trace (thermal (Hf.H x).energy * E) =
        (a₀ : ℂ) * gibbsPart Hf E c x / ((((a₀ : ℂ) * gibbsPart Hf 1 c x).re : ℝ) : ℂ) := by
  set V : ℝ := 2 ^ (L ^ 2) with hV
  have hV0 : 0 < V := by positivity
  have hec : Real.exp (-c) = Real.exp (-B) * V⁻¹ := by
    rw [hc, neg_add, Real.exp_add, Real.exp_neg (Real.log V), Real.exp_log hV0]
  have ha₀0 : 0 < a₀ := by rw [ha₀]; positivity
  obtain ⟨h1, h2⟩ := trace_gibbs_pos (Hf.H x).energy (energy_isHermitian _)
  set t : ℝ := (trace (NormedSpace.exp (-(Hf.H x).energy))).re with ht
  have h3 : Real.exp (-B) ≤ t := (Real.exp_le_exp.mpr (neg_le_neg (hB x))).trans h2
  have ht0 : 0 < t := (Real.exp_pos _).trans_le h3
  have h4 : (a₀ : ℂ) * gibbsPart Hf 1 c x = ((a₀ * (Real.exp (-c) * t) : ℝ) : ℂ) := by
    rw [gibbsPart, Matrix.mul_one, h1]; push_cast; ring
  refine ⟨fun E hE => ?_, ?_, fun E => ?_⟩
  · rw [gibbsPart, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hec]
    have h5 : ‖NormedSpace.exp (-(Hf.H x).energy) * E‖ ≤ Real.exp B := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hE).trans ?_)
      refine (norm_exp_le_of_banach _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_neg]; exact hB x
    have h6 := (norm_trace_le_card (NormedSpace.exp (-(Hf.H x).energy) * E)).trans
      (mul_le_mul_of_nonneg_left h5 hV0.le)
    calc _ ≤ Real.exp (-B) * V⁻¹ * (V * Real.exp B) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 1 := by rw [Real.exp_neg]; field_simp
  · rw [h4, Complex.ofReal_re]
    have h5 : a₀ * (Real.exp (-c) * t) = Real.exp B * t := by
      rw [ha₀, hec, show (2 : ℝ) * B = B + B by ring, Real.exp_add, Real.exp_neg]; field_simp
    rw [h5]
    calc (1 / 4 : ℝ) ≤ 1 := by norm_num
      _ = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  · rw [h4, Complex.ofReal_re]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have he : ((Real.exp (-c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have ha' : (a₀ : ℂ) ≠ 0 := by exact_mod_cast ha₀0.ne'
    rw [thermal, h1, Matrix.smul_mul, trace_smul, smul_eq_mul, gibbsPart]
    push_cast
    field_simp

/-- **The rules for small tori, for any bounds of the energy.** The number `B` bounds the norm of the energy
and `D` bounds its digit norm. -/
theorem localRules_of_energy (Hf : InputHam 𝒳 2 R b ε) {B D : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖(Hf.H x).energy‖ ≤ B) (hD : ∀ u, digitNorm 𝒳.R (fun y => (Hf.H (u, y)).energy) ≤ D)
    (valid : Set 𝒳.Cfg) (k : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    LocalRules 𝒳 valid 1 k (k * L) L 1 1 (Real.exp D) (Real.exp (2 * B) * 2 ^ (L ^ 2)) η (fun _ _ => 1 / 2)
      fun x O => trace (thermal (Hf.H x).energy * O) := by
  set V : ℝ := 2 ^ (L ^ 2) with hV
  have hV1 : 1 ≤ V := one_le_pow₀ (by norm_num)
  have hV0 : 0 < V := by linarith
  have hD0 : 0 ≤ D := (digitNorm_nonneg 𝒳.one_le_R).trans (hD fun _ => false)
  set c : ℝ := B + Real.log V with hc
  have hA : Real.exp (-c) * (V * Real.exp D) ≤ Real.exp D := by
    have h1 : Real.exp (-c) = Real.exp (-B) * V⁻¹ := by
      rw [hc, neg_add, Real.exp_add, Real.exp_neg (Real.log V), Real.exp_log hV0]
    have h2 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-c) * (V * Real.exp D) = Real.exp (-B) * Real.exp D := by rw [h1]; field_simp
      _ ≤ 1 * Real.exp D := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := one_mul _
  have hA1 : 1 ≤ Real.exp D := Real.one_le_exp hD0
  set a₀ : ℝ := Real.exp (2 * B) * V with ha₀
  have ha₀1 : 1 ≤ a₀ := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hV1
  have ha₀n : ‖(a₀ : ℂ)‖ ≤ a₀ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hquot := gibbs_quotient Hf hB hc ha₀
  -- the scalar functions
  let part : ∀ E : Op (Site L) 2, ‖E‖ ≤ 1 → ScalarLetter 𝒳 L (Real.exp D) := fun E hE =>
    { fn := gibbsPart Hf E c
      patch := univ
      diam := diamLE_univ_torus
      loc := fun x x' h => by
        have h1 : (Hf.H x).energy = (Hf.H x').energy :=
          sum_congr rfl fun Z _ => Hf.loc Z x x' (h.mono (subset_univ Z))
        rw [gibbsPart, gibbsPart, h1]
      norm_le := fun x => (hquot x).1 E hE
      digits := fun u => (digitNorm_gibbsPart_le Hf hE c (hD u)).trans hA }
  let one : ScalarLetter 𝒳 L (Real.exp D) :=
    { fn := fun _ => 1
      patch := ∅
      diam := fun x hx => absurd hx (notMem_empty x)
      loc := fun _ _ _ => rfl
      norm_le := fun _ => by simp
      digits := fun u => by rw [digitNorm_const, norm_one]; exact hA1 }
  have single : ∀ (s : ScalarLetter 𝒳 L (Real.exp D)) (a : ℂ), ‖a‖ ≤ a₀ →
      LocalSum 𝒳 L (Real.exp D) a₀ 1 1 fun x => a * s.fn x := fun s a ha =>
    ⟨fun _ => a, fun _ _ => s, fun _ => ha, fun x => by simp⟩
  refine ⟨fun f => ⟨fun x => (1 / 2 : ℂ) * one.fn x, fun x => (1 : ℂ) * one.fn x, single one _ ?_,
    single one _ ?_, fun x _ => ⟨?_, ?_⟩⟩, fun S _ _ a b' =>
      ⟨fun x => (a₀ : ℂ) * gibbsPart Hf (matrixUnit S a b') c x, fun x => (a₀ : ℂ) * gibbsPart Hf 1 c x,
      single (part _ (norm_matrixUnit_le S a b')) _ ha₀n,
      single (part 1 norm_one.le) _ ha₀n, fun x _ => ⟨(hquot x).2.1, ?_⟩⟩, fun S T hST hfar a b' x _ => ?_⟩
  · refine le_trans ?_ ha₀1; norm_num
  · rw [norm_one]; exact ha₀1
  · change (1 / 4 : ℝ) ≤ ((1 : ℂ) * 1).re
    norm_num
  · change |(1 / 2 : ℝ) - ((1 / 2 : ℂ) * 1).re / ((1 : ℂ) * 1).re| ≤ η
    norm_num
    exact hη
  · rw [← (hquot x).2.2, sub_self, norm_zero]; exact hη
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

end Energy

/-! ### The numbers -/

section Numbers

theorem cube_le_four_mul_two_pow (t : ℕ) : t ^ 3 ≤ 4 * 2 ^ t := by
  rcases Nat.lt_or_ge t 5 with h | h
  · interval_cases t <;> norm_num
  · induction t, h using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have h1 : 3 * t ^ 2 + 3 * t + 1 ≤ t ^ 3 := by nlinarith [Nat.mul_le_mul_right (t ^ 2) ht]
      calc (t + 1) ^ 3 = t ^ 3 + (3 * t ^ 2 + 3 * t + 1) := by ring
        _ ≤ 4 * 2 ^ t + 4 * 2 ^ t := by omega
        _ = 4 * 2 ^ (t + 1) := by ring

/-- **The constant in front of the powers of `Q`.** The logarithm of the cost is at most a small multiple of
`t³`, up to an explicit constant. -/
theorem cost_absorb {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (ht : 1 ≤ t) :
    C * t ^ 2 * (1 + Real.log t) ≤ δ * t ^ 3 + 2 * C * (2 * C / δ) ^ 5 := by
  obtain ⟨r, hr1, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ t = r ^ 2 :=
    ⟨√t, Real.one_le_sqrt.mpr ht, (Real.sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  have h1 : 1 + Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have h2 : C * (r ^ 2) ^ 2 * (1 + Real.log (r ^ 2)) ≤ 2 * C * r ^ 5 := by
    calc C * (r ^ 2) ^ 2 * (1 + Real.log (r ^ 2)) ≤ C * (r ^ 2) ^ 2 * (2 * r) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  refine h2.trans ?_
  have h3 : 0 ≤ 2 * C * (2 * C / δ) ^ 5 := by positivity
  rcases le_or_gt (2 * C / δ) r with h | h
  · have h4 : 2 * C ≤ δ * r := by rwa [div_le_iff₀' hδ] at h
    calc 2 * C * r ^ 5 ≤ δ * r * r ^ 5 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = δ * (r ^ 2) ^ 3 := by ring
      _ ≤ _ := by linarith
  · have h4 : r ^ 5 ≤ (2 * C / δ) ^ 5 := pow_le_pow_left₀ hr0.le h.le 5
    calc 2 * C * r ^ 5 ≤ 2 * C * (2 * C / δ) ^ 5 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by linarith [mul_nonneg hδ.le (pow_nonneg (sq_nonneg r) 3)]

/-- The numbers `l`, `D` and `q` for a length scale `t` that is larger than all other constants. Then the
constant in the cost is absolute. -/
theorem exists_numbers : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (V w β : ℕ) (K₀ : ℝ) (p t ϱ : ℕ) (η A P : ℝ), 1 ≤ t → K₀ ≤ t →
    V * (1 + w * (2 + β)) ≤ t → V * (w * 2) ≤ t → 0 < η → p ≤ 2 * t ^ 3 → Real.log (1 / η) ≤ (t : ℝ) ^ 3 →
      A ≤ Real.exp K₀ → P ≤ Real.exp K₀ → t ≤ ϱ →
      ∃ l D q : ℕ, (A ≤ 2 ^ l ∧ P ≤ 2 ^ l ∧ 1 ≤ 2 ^ l ∧ 1 + 1 ≤ 2 ^ l ∧ V * (w * p) + 1 ≤ 2 ^ l ∧
        q + 7 + 4 * l + 3 ≤ ϱ * (D + 1)) ∧ 1 / 2 ^ q ≤ η ∧
          (localCost 1 1 (V * (1 + w * (2 * t + β))) (V * (w * p)) D l 2 q : ℝ) ≤
            Real.exp (C' * (t : ℝ) ^ 2 * (1 + Real.log t)) := by
  obtain ⟨C', hC', h⟩ := exists_localSizes (K := 3) (by norm_num) 0 4 (C := 3) (by norm_num)
  refine ⟨C', hC', fun V w β K₀ p t ϱ η A P ht hK₀ ha hb hη hp hlog hA hP hϱ => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht1
  have ht3 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ ht1
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hexp : Real.exp K₀ ≤ Real.exp (3 * (t : ℝ) ^ (3 + 0)) := by
    refine Real.exp_le_exp.mpr (hK₀.trans ?_)
    have h1 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht1 (by norm_num)
    change (t : ℝ) ≤ 3 * (t : ℝ) ^ 3
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 * Real.log (1 / η)⌉₊ := ⟨_, rfl⟩
  have hq1 : (q : ℝ) ≤ 3 * (t : ℝ) ^ 3 := by
    have h4 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 3 + 1 := by
      rw [hq]
      refine (Nat.cast_le.mpr (Nat.ceil_le_ceil
        (by linarith : 2 * Real.log (1 / η) ≤ 2 * (t : ℝ) ^ 3))).trans ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have ha1 : ((V * (1 + w * (2 * t + β)) : ℕ) : ℝ) ≤ 3 * (t : ℝ) ^ (3 - 1) := by
    have h4 : V * (1 + w * (2 * t + β)) ≤ t ^ 2 := by
      have h5 : 2 * t + β ≤ (2 + β) * t := by nlinarith
      calc V * (1 + w * (2 * t + β)) ≤ V * (1 * t + w * ((2 + β) * t)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ h5))
        _ = V * (1 + w * (2 + β)) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right _ ha
        _ = _ := (sq t).symm
    have h5 : ((V * (1 + w * (2 * t + β)) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast h4
    change _ ≤ 3 * (t : ℝ) ^ 2
    linarith
  have hb1 : ((V * (w * p) : ℕ) : ℝ) ≤ 3 * (t : ℝ) ^ 4 := by
    have h4 : V * (w * p) ≤ t ^ 4 := by
      calc V * (w * p) ≤ V * (w * (2 * t ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
        _ = V * (w * 2) * t ^ 3 := by ring
        _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    have h5 : ((V * (w * p) : ℕ) : ℝ) ≤ (t : ℝ) ^ 4 := by exact_mod_cast h4
    linarith [pow_nonneg ht0 4]
  obtain ⟨l, D, h4, h5, h6, h7, h8, h9, h10⟩ := h (t := t) (m := 1) (N := 1) (ϱ := ϱ) (q := q) ht
    (hA.trans hexp) (hP.trans hexp) (by rw [Nat.cast_one]; exact Real.one_le_exp (by positivity))
    (by rw [Nat.cast_one]; change (1 : ℝ) ≤ 3 * (t : ℝ) ^ 2; linarith) ha1 hb1 hq1
    (by rw [zero_add, pow_one]; exact hϱ)
  refine ⟨l, D, q, ⟨h4, h5, h6, h7, h8, h9⟩, ?_, h10⟩
  have h11 := exp_le_two_pow (l := q) (by rw [hq]; exact Nat.le_ceil (2 * Real.log (1 / η)))
  rw [Real.exp_log (by positivity)] at h11
  rwa [one_div_le (by positivity) hη]

end Numbers

/-! ### The sizes of the circuits -/

section Sizes
variable {L₀ R p t : ℕ} {b η : ℝ}

/-- The influence of the low digits on a term is bounded. -/
theorem lowBound_le (hp : p ≤ 2 * t ^ 3) : InputShape.lowBound R p t ≤ 8 * 2 ^ (3 * ballCard R + 2) := by
  have h1 : (p : ℝ) ≤ 8 * 2 ^ t := by
    have h2 := cube_le_four_mul_two_pow t
    exact_mod_cast hp.trans (by omega : 2 * t ^ 3 ≤ 8 * 2 ^ t)
  rw [InputShape.lowBound, div_le_iff₀ (by positivity)]
  calc 2 ^ (3 * ballCard R + 2) * (p : ℝ) ≤ 2 ^ (3 * ballCard R + 2) * (8 * 2 ^ t) := by gcongr
    _ = _ := by ring

/-- The logarithm of the bounds for the letters and the coefficients. It is a polynomial in `L₀` and `b`. -/
def logBound (L₀ R : ℕ) (b : ℝ) : ℝ :=
  (L₀ : ℝ) ^ 2 * (2 * inputBound R b + 2 ^ ballCard R * (8 * 2 ^ (3 * ballCard R + 2)) + 1)

/-- The bound for the digit norm of the energy. -/
def digitBound (L R : ℕ) (b : ℝ) (p t : ℕ) : ℝ :=
  (L : ℝ) ^ 2 * (inputBound R b + 2 ^ ballCard R * InputShape.lowBound R p t)

theorem bounds_le {L : ℕ} (hL : L ≤ L₀) (hp : p ≤ 2 * t ^ 3) :
    Real.exp (digitBound L R b p t) ≤ Real.exp (logBound L₀ R b) ∧
      Real.exp (2 * ((L : ℝ) ^ 2 * inputBound R b)) * 2 ^ (L ^ 2) ≤ Real.exp (logBound L₀ R b) := by
  have hB := inputBound_nonneg R b
  have hε := lowBound_le (R := R) hp
  have hε0 := lowBound_nonneg R p t
  have hV : (L : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) (by exact_mod_cast hL) 2
  have hV0 : (0 : ℝ) ≤ (L₀ : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) ≤ 2 ^ ballCard R * (8 * 2 ^ (3 * ballCard R + 2)) := by positivity
  have hc1 : (2 : ℝ) ^ ballCard R * InputShape.lowBound R p t ≤
      2 ^ ballCard R * (8 * 2 ^ (3 * ballCard R + 2)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  constructor
  · refine Real.exp_le_exp.mpr ?_
    rw [digitBound, logBound]
    exact mul_le_mul hV (by linarith) (by positivity) hV0
  · have h1 : (2 : ℝ) ^ (L ^ 2) ≤ Real.exp ((L : ℝ) ^ 2) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (L ^ 2) ≤ Real.exp 1 ^ (L ^ 2) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [logBound]
    calc 2 * ((L : ℝ) ^ 2 * inputBound R b) + (L : ℝ) ^ 2 = (L : ℝ) ^ 2 * (2 * inputBound R b + 1) := by ring
      _ ≤ _ := mul_le_mul hV (by linarith) (by positivity) hV0

/-- The length scale is at least this number. -/
def threshold (L₀ R : ℕ) (b : ℝ) : ℕ :=
  ⌈logBound L₀ R b⌉₊ + L₀ ^ 2 * (1 + 2 ^ (3 * ballCard R + 1) * (2 + (ballCard R + 2 + ⌈b⌉₊ + 2))) +
    L₀ ^ 2 * (2 ^ (3 * ballCard R + 1) * 2) + 1

/-- **The sizes of the circuits on small tori**, for a length scale `t` above the threshold. The accuracy is
`e^{-t^3}`, and the constant in the cost is absolute. -/
theorem exists_sizes : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (L₀ R : ℕ) (b : ℝ) (L : ℕ) [NeZero L], L ≤ L₀ →
    ∀ (p t : ℕ) (η : ℝ), threshold L₀ R b ≤ t → 0 < η → p ≤ 2 * t ^ 3 → Real.log (1 / η) ≤ (t : ℝ) ^ 3 →
      ∃ a b' D l ϱ q : ℕ, LocalSizes (shape L R b p t).bits L (Real.exp (digitBound L R b p t))
        (Real.exp (2 * ((L : ℝ) ^ 2 * inputBound R b)) * 2 ^ (L ^ 2)) 1 1 a b' D l ϱ (q + 7) ∧ 1 / 2 ^ q ≤ η ∧
          (localCost 1 1 a b' D l 2 q : ℝ) ≤ Real.exp (C' * (t : ℝ) ^ 2 * (1 + Real.log t)) := by
  obtain ⟨C', hC', h⟩ := exists_numbers
  refine ⟨C', hC', fun L₀ R b L _ hL p t η ht hη hp hlog => ?_⟩
  obtain ⟨hA, hP⟩ := bounds_le (R := R) (b := b) hL hp
  rw [threshold] at ht
  have hK : logBound L₀ R b ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  obtain ⟨l, D, q, ⟨h4, h5, h6, h7, h8, h9⟩, h10, h11⟩ := h (L₀ ^ 2) (2 ^ (3 * ballCard R + 1))
    (ballCard R + 2 + ⌈b⌉₊ + 2) (logBound L₀ R b) p t (t + ballCard R + 3) η _ _ (by omega) hK (by omega)
    (by omega) hη hp hlog hA hP (by omega)
  refine ⟨_, _, D, l, t + ballCard R + 3, q,
    ⟨fun Q _ => ?_, fun Q _ => ?_, h4, h5, h6, h7, h8, fun j => ?_, h9⟩, h10, h11⟩
  · have h12 := InputShape.card_bitsAt_le (𝒮 := shape L R b p t) (c := 1)
      (fun y => (card_le_univ _).trans (Fintype.card_fin 1).le) Q
    have e : (shape L R b p t).p₁ + ⌈b⌉₊ + 2 = 2 * t + (ballCard R + 2 + ⌈b⌉₊ + 2) := by
      change 2 * t + (ballCard R + 2) + ⌈b⌉₊ + 2 = _
      omega
    rw [e] at h12
    exact h12.trans (Nat.mul_le_mul_right _ (card_le_sq hL Q))
  · exact (InputShape.card_digitsAt_le Q).trans (Nat.mul_le_mul_right _ (card_le_sq hL Q))
  · have h12 := InputShape.two_pow_le_weight (𝒮 := shape L R b p t) j
    have e : (shape L R b p t).p₁ + 1 - (shape L R b p t).p₂ = t + ballCard R + 3 := by
      change 2 * t + (ballCard R + 2) + 1 - t = _
      omega
    rwa [e] at h12

/-- **The rules for the local computations on a small torus**, with bounds that are exponentials of a
polynomial. -/
theorem localRules (L R k : ℕ) [NeZero L] (b : ℝ) (p t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    LocalRules (shape L R b p t).bits (shape L R b p t).valid (shape L R b p t).d k (k * L) L 1 1
      (Real.exp (digitBound L R b p t)) (Real.exp (2 * ((L : ℝ) ^ 2 * inputBound R b)) * 2 ^ (L ^ 2)) η
      ((shape L R b p t).condProb (SmallRules.measurement L R b p t))
      ((shape L R b p t).branchMean (SmallRules.measurement L R b p t)) := by
  have hB := inputBound_nonneg R b
  have h := localRules_of_energy (shape L R b p t).ham (B := (L : ℝ) ^ 2 * inputBound R b)
    (D := digitBound L R b p t) (by positivity) (norm_energy_le _)
    (digitNorm_energy_le _ (lowBound_nonneg R p t)) (shape L R b p t).valid k hη
  have e1 : (shape L R b p t).condProb (SmallRules.measurement L R b p t) = fun _ _ => 1 / 2 :=
    funext fun f => funext fun x => condProb_eq t f x
  have e2 : (shape L R b p t).branchMean (SmallRules.measurement L R b p t) =
      fun x O => trace (thermal ((shape L R b p t).ham.H x).energy * O) :=
    funext fun x => funext fun O => branchMean_eq t x O
  rw [e1, e2]
  exact h

/-- **All constants are polynomials in `L₀` and `b`.** -/
theorem exists_exponent (R k : ℕ) {C ξ : ℝ} (hC : 0 ≤ C) (hξ : 0 < ξ) : ∃ e : ℕ, ∀ (b : ℝ), 0 ≤ b → ∀ L₀ : ℕ,
    ξ + 2 * C * (32 * C * (threshold L₀ R b : ℝ) ^ 3 / ξ) ^ 5 + (k * L₀ + 1) ≤ ((L₀ : ℝ) + b + 2) ^ e := by
  let ι := {x : ℝ × ℕ // 0 ≤ x.1}
  let m : ι → ℕ := fun i => i.1.2 + ⌈i.1.1⌉₊ + 2
  have hm : ∀ i, 2 ≤ m i := fun i => Nat.le_add_left _ _
  have hmr : ∀ i : ι, (m i : ℝ) = i.1.2 + ⌈i.1.1⌉₊ + 2 := fun i => by push_cast [m]; ring
  have hL : PowerLE m fun i => (i.1.2 : ℝ) := PowerLE.self.mono fun i => by
    rw [hmr]; linarith [(Nat.cast_nonneg ⌈i.1.1⌉₊ : (0 : ℝ) ≤ _)]
  have hceil : PowerLE m fun i => (⌈i.1.1⌉₊ : ℝ) := PowerLE.self.mono fun i => by
    rw [hmr]; linarith [(Nat.cast_nonneg i.1.2 : (0 : ℝ) ≤ _)]
  have hb : PowerLE m fun i => |i.1.1| := hceil.mono fun i => by
    rw [abs_of_nonneg i.2]; exact Nat.le_ceil _
  have hL2 : PowerLE m fun i => (i.1.2 : ℝ) ^ 2 := hL.pow (fun _ => Nat.cast_nonneg _) 2
  have c : ∀ x : ℝ, PowerLE m fun _ => x := PowerLE.const hm
  -- the threshold
  have hB : PowerLE m fun i => inputBound R i.1.1 :=
    (c _).mul ((hb.add hm (c (1 / 2))).add hm (c (2 ^ (ballCard R + 1)))) (fun _ => by positivity)
      fun _ => by positivity
  have hB0 : ∀ i : ι, 0 ≤ inputBound R i.1.1 := fun i => inputBound_nonneg R _
  have hlog : PowerLE m fun i => logBound i.1.2 R i.1.1 :=
    hL2.mul (((hB.const_mul hm 2 hB0).add hm (c _)).add hm (c 1)) (fun _ => by positivity)
      fun i => by have := hB0 i; positivity
  have hlog0 : ∀ i : ι, 0 ≤ logBound i.1.2 R i.1.1 := fun i => by
    have := hB0 i; unfold logBound; positivity
  have hT : PowerLE m fun i => (threshold i.1.2 R i.1.1 : ℝ) := by
    have h1 := (((hlog.ceil hm hlog0).add hm (hL2.mul ((c 1).add hm ((c (2 ^ (3 * ballCard R + 1))).mul
      ((c 2).add hm (((c (ballCard R + 2)).add hm hceil).add hm (c 2))) (fun _ => by positivity)
        fun _ => by positivity)) (fun _ => by positivity) fun _ => by positivity)).add hm
      (hL2.mul (c (2 ^ (3 * ballCard R + 1) * 2)) (fun _ => by positivity) fun _ => by positivity)).add hm
        (c 1)
    refine h1.mono fun i => le_of_eq ?_
    rw [threshold]; push_cast; ring
  have hT3 := hT.pow (fun _ => Nat.cast_nonneg _) 3
  -- the sum of all constants
  have h2 : PowerLE m fun i =>
      ξ + 2 * C * (32 * C * (threshold i.1.2 R i.1.1 : ℝ) ^ 3 / ξ) ^ 5 + (k * i.1.2 + 1) := by
    have h3 := ((c ξ).add hm (((hT3.const_mul hm (32 * C / ξ) fun _ => by positivity).pow
      (fun _ => by positivity) 5).const_mul hm (2 * C) fun _ => by positivity)).add hm
      ((hL.const_mul hm k fun _ => Nat.cast_nonneg _).add hm (c 1))
    refine h3.mono fun i => le_of_eq ?_
    congr 3
    ring
  obtain ⟨e, he⟩ := h2
  refine ⟨2 * e, fun b hb0 L₀ => (he ⟨(b, L₀), hb0⟩).trans ?_⟩
  rw [pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ e
  rw [hmr]
  have h4 := (Nat.ceil_lt_add_one hb0).le
  have h5 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  change (L₀ : ℝ) + ⌈b⌉₊ + 2 ≤ _
  nlinarith

end Sizes

end SmallRulesSized

open SmallRulesSized SmallRules AssemblyNumbers

/-- **The rules for small tori, with explicit constants.** For fixed `R`, `k` and `ξ` the constants are
exponentials of a power of `L₀ + b + 2`. The measurement has one label without effect. -/
theorem exists_small_rules_sized (R k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ e : ℕ, ∀ {b : ℝ}, 0 ≤ b →
    ∀ {Λ : ℝ}, 4 ≤ Λ → ∀ (L₀ L : ℕ) [NeZero L], L ≤ L₀ → ∀ (p : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 4 →
    ∃ 𝓡 : Rules L R k b p Λ η,
      (𝓡.d : ℝ) ≤ Real.exp ((L₀ + b + 2) ^ e) * (L : ℝ) ^ 2 * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.cost : ℝ) ≤ Real.exp ((L₀ + b + 2) ^ e) * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ ∧
      (𝓡.D + 1 : ℝ) ≤ Real.exp ((L₀ + b + 2) ^ e) * (2 ^ p * (2 * (L : ℝ) ^ 2) / η) ^ ξ := by
  obtain ⟨C, hC, h₁⟩ := SmallRulesSized.exists_sizes
  obtain ⟨e, he⟩ := exists_exponent R k hC hξ
  refine ⟨e, fun {b} hb {Λ} hΛ L₀ L _ hL p η hη hη' => ?_⟩
  replace he := he b hb L₀
  set Y : ℝ := ((L₀ : ℝ) + b + 2) ^ e with hY
  set T : ℕ := threshold L₀ R b with hT
  have hT1 : (1 : ℝ) ≤ T := by
    have : 1 ≤ T := by rw [hT, threshold]; omega
    exact_mod_cast this
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  obtain ⟨hQ8, -⟩ := inputNumber_bounds (p := p) hL1 hη hη'
  obtain ⟨hE0, -, hpE, hηE⟩ := log_inputNumber_bounds (p := p) hL1 hη hη'
  set Q := inputNumber L p η with hQ
  have hQ1 : 1 ≤ Q := by linarith
  -- the length scale
  set E : ℝ := (T : ℝ) ^ 3 with hE
  have hE1 : 1 ≤ E := one_le_pow₀ hT1
  have hEQ : Real.log Q + 1 ≤ E * (Real.log Q + 1) := le_mul_of_one_le_left (by linarith) hE1
  set t := scaleNumber 3 (E * (Real.log Q + 1)) with ht
  have ht1 : 1 ≤ t := one_le_scaleNumber _ _
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hTt : T ≤ t := le_scaleNumber three_ne_zero (le_mul_of_one_le_right (by linarith) (by linarith))
  have ht2 : E * (Real.log Q + 1) ≤ (t : ℝ) ^ 3 := le_scaleNumber_pow three_ne_zero (by nlinarith)
  have ht3 : (t : ℝ) ^ 3 ≤ 16 * E * (Real.log Q + 1) := by
    have h3 : (t : ℝ) ^ 3 ≤ 2 ^ 3 * (E * (Real.log Q + 1) + 1) :=
      scaleNumber_pow_le three_ne_zero (by nlinarith)
    linarith
  have hp : p ≤ 2 * t ^ 3 := by
    have h3 : (p : ℝ) ≤ 2 * (t : ℝ) ^ 3 := by linarith
    exact_mod_cast h3
  obtain ⟨a, b', D, l, ϱ, q, h3, h4, h5⟩ := h₁ L₀ R b L hL p t η hTt hη hp (by linarith)
  -- the constants
  have hpow : 1 ≤ Q ^ ξ := Real.one_le_rpow hQ1 hξ.le
  set M : ℝ := 2 * C * (32 * C * E / ξ) ^ 5 with hM
  have hM0 : 0 ≤ M := by positivity
  have hk0 : (0 : ℝ) ≤ k * L₀ := by positivity
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Real.exp Y := Real.one_le_exp hY0
  have hcost : Real.exp (C * (t : ℝ) ^ 2 * (1 + Real.log t)) ≤ Real.exp Y * Q ^ ξ := by
    have h6 := cost_absorb hC (by positivity : 0 < ξ / (16 * E)) htr
    have h7 : 2 * C / (ξ / (16 * E)) = 32 * C * E / ξ := by field_simp; ring
    rw [h7, ← hM] at h6
    have h8 : ξ / (16 * E) * (t : ℝ) ^ 3 ≤ ξ * (Real.log Q + 1) := by
      calc ξ / (16 * E) * (t : ℝ) ^ 3 ≤ ξ / (16 * E) * (16 * E * (Real.log Q + 1)) :=
            mul_le_mul_of_nonneg_left ht3 (by positivity)
        _ = _ := by field_simp
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  let 𝓡 : Rules L R k b p Λ η :=
    { toInputShape := shape L R b p t
      d_pos := one_pos
      measurement := SmallRules.measurement L R b p t
      good := fun x _ => goodMeasurement_trivial _ hΛ
      D := k * L
      ρ := L
      m := 1
      N := 1
      A := Real.exp (digitBound L R b p t)
      P := Real.exp (2 * ((L : ℝ) ^ 2 * inputBound R b)) * 2 ^ (L ^ 2)
      rules := SmallRulesSized.localRules L R k b p t hη.le
      tableBits := a
      lowDigits := b'
      order := D
      l := l
      ϱ := ϱ
      q := q
      sizes := h3
      accuracy := h4 }
  refine ⟨𝓡, ?_, ?_, ?_⟩
  · have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL1)
    change ((1 : ℕ) : ℝ) ≤ Real.exp Y * (L : ℝ) ^ 2 * Q ^ ξ
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hY1 hL2) hpow
  · exact h5.trans hcost
  · change ((k * L : ℕ) : ℝ) + 1 ≤ Real.exp Y * Q ^ ξ
    have h6 : ((k * L : ℕ) : ℝ) ≤ k * L₀ := by exact_mod_cast Nat.mul_le_mul_left k hL
    have h7 : ((k * L : ℕ) : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
    exact h7.trans (le_mul_of_one_le_right (by linarith) hpow)

end LocalExpectations
