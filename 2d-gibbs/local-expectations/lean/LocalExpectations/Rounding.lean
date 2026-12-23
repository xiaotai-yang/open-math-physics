import LocalExpectations.BiasBound
import Gibbs.Fourier.Signal
import GibbsDepth.Support
import GibbsDepth.TorusGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Stability under rounding the input

This file proves Appendix A of *Classical estimation of local observables in two-dimensional quantum Gibbs
states*. The algorithm reads finitely many binary digits of the local terms `K_Z = β h_Z` and of the
observable `O`. Theorem 1 is about the equilibration time of the original data, so we compare the two
semigroups.

* `norm_flow_sub_le` is Lemma 10 for any finite system and any list of Hermitian jumps `P k` of norm at most
  one: `‖𝒬̃_T - 𝒬_T‖ ≤ C #κ T ‖K̃ - K‖` with a numerical constant `C`.
* `IsRounding p A B` says that `B` is a rounding of the matrix `A` to `p` binary digits. Eq. (67) consists of
  `norm_sum_sub_le` for the energy, and `norm_scaled_le`, `norm_scaled_sub_le` for the observable, which is
  divided by `1 + 2^{k+1-p}` after rounding (`scaled`).
* `exists_input_precision` is the conclusion of Appendix A. With enough digits the rounded terms form again
  an interaction, with the bound `b + 1`, and `‖𝒬̃_T(Õ) - μ‖ ≤ ‖𝒬_T(O) - μ‖ + ε/32` for every number `μ`.
* `two_pow_inputBits` shows that the number of digits in Eq. (7) is enough.
* `Measurement.abs_mean_sq_mul_le_rounded` is Lemma 1 for the rounded dynamics with `a = 5 ε / 32` and the
  original center `μ`.

**The bound is better than in the paper.** Eq. (68) has the additional factor `1 + n Δ`. It comes from a
cutoff of the multiplier in the drift `B` at the scale of the norm of `K`. The library `Gibbs` writes the
drift as an integral over the real time of the evolved jumps, with an integrable weight that does not depend
on the spectrum. So the change of the drift can be bounded in the same way as the change of the gain.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

/-! ### Lemma 10 -/

namespace Rounding

section General
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Duhamel's formula for two semigroups, the second one of contractions. -/
theorem norm_evolution_sub_le (L M : X →L[ℂ] X) {c : ℝ}
    (hM : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖Gibbs.evolution M t x‖ ≤ ‖x‖) (x : X)
    (hc : ∀ t : ℝ, 0 ≤ t → ‖(L - M) (Gibbs.evolution L t x)‖ ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    ‖Gibbs.evolution L t x - Gibbs.evolution M t x‖ ≤ t * c := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  haveI : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X
  have h := Gibbs.duhamel_bound (L := L) (M := M) (1 : X →L[ℂ] X) x ht (B := fun s => s * c)
    (b := fun _ => c) (fun s => by simpa using (hasDerivAt_id s).mul_const c) fun s hs => by
      refine (hM _ (sub_nonneg.mpr hs.2) _).trans ?_
      exact hc s hs.1
  simpa using h

end General

section Seeds
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The real-time translates of one matrix under two energies differ by at most `2 |t| ‖D - E‖`. -/
theorem norm_rotate_sub_le (D E : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : ‖P‖ ≤ 1) (t : ℝ) :
    ‖D.rotate t P - E.rotate t P‖ ≤ 2 * ‖D.mat - E.mat‖ * |t| := by
  have key (b : ℝ) (hb : |b| ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
      ‖Gibbs.flow (Gibbs.ham b D.mat) s P - Gibbs.flow (Gibbs.ham b E.mat) s P‖ ≤
        s * (2 * ‖D.mat - E.mat‖) := by
    refine norm_evolution_sub_le _ _ (fun u _ x => E.flow_norm b u x) P (fun u _ => ?_) hs
    have h1 : Gibbs.ham b D.mat - Gibbs.ham b E.mat = Gibbs.ham b (D.mat - E.mat) := by
      apply ContinuousLinearMap.ext
      intro A
      rw [ContinuousLinearMap.sub_apply, Gibbs.ham_apply, Gibbs.ham_apply, Gibbs.ham_apply, ← smul_sub]
      congr 1
      noncomm_ring
    rw [h1]
    refine ((Gibbs.ham b (D.mat - E.mat)).le_opNorm _).trans ?_
    calc _ ≤ 2 * ‖D.mat - E.mat‖ * 1 :=
          mul_le_mul (Gibbs.ham_bound hb _) ((D.flow_norm b u P).trans hP) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  rcases le_total 0 t with h | h
  · have := key 1 (by norm_num) t h
    rw [Gibbs.Energy.flow_eq_rotate, Gibbs.Energy.flow_eq_rotate, mul_one] at this
    rw [abs_of_nonneg h]
    linarith
  · have := key (-1) (by norm_num) (-t) (by linarith)
    rw [Gibbs.Energy.flow_eq_rotate, Gibbs.Energy.flow_eq_rotate, neg_mul_neg, mul_one] at this
    rw [abs_of_nonpos h]
    linarith

variable [Nonempty ι]

/-- The generators of one jump for two energies. -/
theorem norm_single_sub_le (D E : Gibbs.Energy ι) {P : Gibbs.Op ι} (hP : ‖P‖ ≤ 1) (A : Gibbs.Op ι) :
    ‖Gibbs.CKG.single D P A - Gibbs.CKG.single E P A‖ ≤
      Gibbs.CKG.Modes.seedCost * (2 * ‖D.mat - E.mat‖) * ‖A‖ := by
  rw [Gibbs.CKG.single_modes, Gibbs.CKG.single_modes]
  refine Gibbs.CKG.Modes.action_difference (by positivity) (Gibbs.CKG.modes_unit D hP)
    (Gibbs.CKG.modes_unit E hP) (fun t => ?_) A
  rw [Gibbs.Energy.modes_signal, Gibbs.Energy.modes_signal]
  refine (norm_rotate_sub_le D E hP t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.add_one_le_exp |t|]

variable {κ : Type*} [Fintype κ]

theorem norm_generator_sub_le (D E : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, ‖P k‖ ≤ 1)
    (A : Gibbs.Op ι) :
    ‖(Gibbs.CKG.generator D P - Gibbs.CKG.generator E P) A‖ ≤
      2 * Gibbs.CKG.Modes.seedCost * Fintype.card κ * ‖D.mat - E.mat‖ * ‖A‖ := by
  rw [ContinuousLinearMap.sub_apply, Gibbs.CKG.generator_apply, Gibbs.CKG.generator_apply,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => norm_single_sub_le D E (hP k) A).trans
    (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Seeds
end Rounding

open Rounding BiasBound

section Semigroups
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {κ : Type*} [Fintype κ]

/-- **Lemma 10** for one observable. -/
theorem norm_flow_apply_sub_le (D E : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (hP1 : ∀ k, ‖P k‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) (O : Gibbs.Op ι) :
    ‖Gibbs.flow (Gibbs.CKG.generator D P) T O - Gibbs.flow (Gibbs.CKG.generator E P) T O‖ ≤
      2 * Gibbs.CKG.Modes.seedCost * Fintype.card κ * T * ‖D.mat - E.mat‖ * ‖O‖ := by
  have h := norm_evolution_sub_le (Gibbs.CKG.generator D P) (Gibbs.CKG.generator E P)
    (c := 2 * Gibbs.CKG.Modes.seedCost * Fintype.card κ * ‖D.mat - E.mat‖ * ‖O‖)
    (fun t ht x => (thermalMap_flow (D := E) hP ht).norm_apply_le x) O
    (fun t ht => ?_) hT
  · refine h.trans (le_of_eq ?_)
    ring
  · refine (norm_generator_sub_le D E hP1 _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact (thermalMap_flow (D := D) hP ht).norm_apply_le O
    · have := Gibbs.CKG.Modes.seedCost_pos
      positivity

/-- **Lemma 10.** The semigroups for the energies `D` and `E` with the same Hermitian jumps `P k` of norm at
most one differ by at most `2 c₀ #κ T ‖D - E‖` in the norm of linear maps on observables. The number `c₀` is
the constant `seedCost` of the library. The factor `1 + n Δ` of Eq. (68) is not needed. -/
theorem norm_flow_sub_le (D E : Gibbs.Energy ι) {P : κ → Gibbs.Op ι} (hP : ∀ k, (P k).IsHermitian)
    (hP1 : ∀ k, ‖P k‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    ‖Gibbs.flow (Gibbs.CKG.generator D P) T - Gibbs.flow (Gibbs.CKG.generator E P) T‖ ≤
      2 * Gibbs.CKG.Modes.seedCost * Fintype.card κ * T * ‖D.mat - E.mat‖ := by
  have := Gibbs.CKG.Modes.seedCost_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun O => ?_
  rw [ContinuousLinearMap.sub_apply]
  exact norm_flow_apply_sub_le D E hP hP1 hT O

/-- **Lemma 10** in the form of Eq. (68). -/
theorem exists_norm_flow_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : Type} [Fintype κ] (D E : Gibbs.Energy ι) (P : κ → Gibbs.Op ι), (∀ k, (P k).IsHermitian) →
    (∀ k, P k * P k = 1) → ∀ T : ℝ, 0 ≤ T →
    ‖Gibbs.flow (Gibbs.CKG.generator D P) T - Gibbs.flow (Gibbs.CKG.generator E P) T‖ ≤
      C * Fintype.card κ * (1 + ‖D.mat‖ + ‖E.mat‖) * T * ‖D.mat - E.mat‖ := by
  have hc := Gibbs.CKG.Modes.seedCost_pos
  refine ⟨2 * Gibbs.CKG.Modes.seedCost, by positivity, ?_⟩
  intro ι _ _ _ κ _ D E P hP hP1 T hT
  have h1 (k : κ) : ‖P k‖ ≤ 1 := by
    have h : P k ∈ unitary (Gibbs.Op ι) := by
      rw [Unitary.mem_iff, star_eq_conjTranspose, (hP k).eq]
      exact ⟨hP1 k, hP1 k⟩
    exact (CStarRing.norm_of_mem_unitary h).le
  refine (norm_flow_sub_le D E hP h1 hT).trans ?_
  have h2 : (1 : ℝ) ≤ 1 + ‖D.mat‖ + ‖E.mat‖ := by linarith [norm_nonneg D.mat, norm_nonneg E.mat]
  have h3 : 2 * Gibbs.CKG.Modes.seedCost * (Fintype.card κ : ℝ) ≤
      2 * Gibbs.CKG.Modes.seedCost * Fintype.card κ * (1 + ‖D.mat‖ + ‖E.mat‖) :=
    le_mul_of_one_le_right (by positivity) h2
  gcongr

end Semigroups

/-! ### Rounding a matrix -/

/-- The matrix `B` is a rounding of `A` to `p` binary digits: the real and the imaginary part of every entry
change by at most `2^{-p}`. -/
def IsRounding {m : Type*} (p : ℕ) (A B : Matrix m m ℂ) : Prop :=
  ∀ i j, |(B i j).re - (A i j).re| ≤ 1 / 2 ^ p ∧ |(B i j).im - (A i j).im| ≤ 1 / 2 ^ p

namespace Rounding

/-- The operator norm is at most the Hilbert--Schmidt norm. -/
theorem opNorm_le_hs {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖A‖ ≤ CkgGap.matHsNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (CkgGap.matHsNorm_nonneg _) fun w => ?_
  change ‖(WithLp.toLp 2 (A *ᵥ w.ofLp) : EuclideanSpace ℂ m)‖ ≤ _
  refine le_of_sq_le_sq ?_ (mul_nonneg (CkgGap.matHsNorm_nonneg _) (norm_nonneg _))
  rw [mul_pow, CkgGap.matHsNorm_sq, CkgGap.matHsNormSq_eq_sum, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  calc ‖∑ j, A i j * w.ofLp j‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖w.ofLp j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        exact sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

/-- The operator norm is at most the dimension times the largest entry. -/
theorem norm_le_card_mul {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤ Fintype.card m * M := by
  refine (opNorm_le_hs A).trans ?_
  rw [CkgGap.matHsNorm, CkgGap.matHsNormSq_eq_sum]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc _ ≤ ∑ _i : m, ∑ _j : m, M ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem norm_entry_le {m : Type*} {p : ℕ} {A B : Matrix m m ℂ} (h : IsRounding p A B) (i j : m) :
    ‖(B - A) i j‖ ≤ 2 / 2 ^ p := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
  refine (add_le_add (h i j).1 (h i j).2).trans (le_of_eq ?_)
  ring

/-- **Eq. (67)** for one local matrix: rounding an operator on `#Z` qubits changes it by at most
`2^{#Z + 1 - p}` in norm. -/
theorem norm_sub_le_of_isRounding {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ} {A B : Op V 2}
    {Z : Finset V} (hA : SupportedOn Z A) (hB : SupportedOn Z B) (h : IsRounding p A B) :
    ‖B - A‖ ≤ 2 ^ (#Z + 1) / 2 ^ p := by
  obtain ⟨M, hM⟩ := (hB.sub hA).exists_embed
  rw [← hM]
  refine (norm_embed_le M).trans ((norm_le_card_mul M (M := 2 / 2 ^ p) (by positivity) fun a b => ?_).trans
    (le_of_eq ?_))
  · have h1 := norm_entry_le h (split Z (a, 0)) (split Z (b, 0))
    rwa [← hM, embed_split, if_pos rfl] at h1
  · rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    ring

end Rounding

/-! ### Rounding the energy -/

section Torus
variable {L : ℕ} [NeZero L]

/-- A set of diameter `R` has at most this number of sites. -/
def ballCard (R : ℕ) : ℕ := (2 * R + 1) ^ 2

namespace Rounding

theorem card_le_of_diamLE {R : ℕ} {Z : Finset (Site L)} (h : DiamLE Z R) : #Z ≤ ballCard R := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Nat.zero_le _
  · refine (card_le_card fun y hy => ?_).trans (Site.card_ball_le x R)
    exact mem_filter_univ _ |>.mpr (h x hx y hy)

open scoped Classical in
/-- At most `2^{(2R+1)²}` sets of diameter at most `R` contain a given site. -/
theorem card_sets_le (R : ℕ) (x : Site L) :
    #{Z : Finset (Site L) | x ∈ Z ∧ DiamLE Z R} ≤ 2 ^ ballCard R := by
  refine (card_le_card (t := (univ.filter fun y => Site.dist x y ≤ R).powerset) fun Z hZ => ?_).trans ?_
  · obtain ⟨hx, hd⟩ := (mem_filter_univ _).mp hZ
    exact mem_powerset.mpr fun y hy => (mem_filter_univ _).mpr (hd x hx y hy)
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (Site.card_ball_le x R)

variable {R p : ℕ} {A B : Finset (Site L) → Op (Site L) 2}

open scoped Classical in
theorem norm_term_sub_le (hA : ∀ Z, SupportedOn Z (A Z)) (hB : ∀ Z, SupportedOn Z (B Z))
    (hA' : ∀ Z, A Z ≠ 0 → DiamLE Z R) (hB' : ∀ Z, B Z ≠ 0 → DiamLE Z R) (h : ∀ Z, IsRounding p (A Z) (B Z))
    (Z : Finset (Site L)) : ‖B Z - A Z‖ ≤ if DiamLE Z R then 2 ^ (ballCard R + 1) / 2 ^ p else 0 := by
  split_ifs with hZ
  · refine (norm_sub_le_of_isRounding (hA Z) (hB Z) (h Z)).trans ?_
    gcongr
    · norm_num
    · exact card_le_of_diamLE hZ
  · have h1 : A Z = 0 := by_contra fun h0 => hZ (hA' Z h0)
    have h2 : B Z = 0 := by_contra fun h0 => hZ (hB' Z h0)
    rw [h1, h2, sub_zero, norm_zero]

/-- The rounding errors of all terms at one site. -/
theorem sum_site_le (hA : ∀ Z, SupportedOn Z (A Z)) (hB : ∀ Z, SupportedOn Z (B Z))
    (hA' : ∀ Z, A Z ≠ 0 → DiamLE Z R) (hB' : ∀ Z, B Z ≠ 0 → DiamLE Z R) (h : ∀ Z, IsRounding p (A Z) (B Z))
    (x : Site L) : ∑ Z with x ∈ Z, ‖B Z - A Z‖ ≤ 2 ^ (2 * ballCard R + 1) / 2 ^ p := by
  classical
  refine (sum_le_sum fun Z _ => norm_term_sub_le hA hB hA' hB' h Z).trans ?_
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((#{Z : Finset (Site L) | x ∈ Z ∧ DiamLE Z R} : ℕ) : ℝ) ≤ 2 ^ ballCard R := by
    exact_mod_cast card_sets_le R x
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_div_assoc, ← pow_add]
  congr 2
  ring

end Rounding

/-- **Eq. (67)** for the energy: `‖K̃ - K‖ ≤ C_R n 2^{-p}` with `n = L²`. -/
theorem norm_sum_sub_le {R p : ℕ} {A B : Finset (Site L) → Op (Site L) 2} (hA : ∀ Z, SupportedOn Z (A Z))
    (hB : ∀ Z, SupportedOn Z (B Z)) (hA' : ∀ Z, A Z ≠ 0 → DiamLE Z R) (hB' : ∀ Z, B Z ≠ 0 → DiamLE Z R)
    (h : ∀ Z, IsRounding p (A Z) (B Z)) :
    ‖∑ Z, B Z - ∑ Z, A Z‖ ≤ 2 ^ (2 * ballCard R + 2) * (L : ℝ) ^ 2 / 2 ^ p := by
  have h1 : ∑ Z, ‖B Z - A Z‖ ≤ ‖B ∅ - A ∅‖ + ∑ x : Site L, ∑ Z with x ∈ Z, ‖B Z - A Z‖ := by
    have h2 : ∑ x : Site L, ∑ Z with x ∈ Z, ‖B Z - A Z‖ = ∑ Z, #Z * ‖B Z - A Z‖ := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun Z _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2, ← Finset.sum_erase_add _ _ (mem_univ ∅), add_comm]
    refine add_le_add le_rfl ((sum_le_sum fun Z hZ => ?_).trans
      (sum_le_univ_sum_of_nonneg fun Z => by positivity))
    have h3 : (1 : ℝ) ≤ #Z := by
      exact_mod_cast (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hZ)).card_pos
    exact le_mul_of_one_le_left (norm_nonneg _) h3
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (h1.trans ?_)
  have h3 : ‖B ∅ - A ∅‖ ≤ 2 / 2 ^ p := by
    simpa using norm_sub_le_of_isRounding (hA ∅) (hB ∅) (h ∅)
  have h4 : ∑ x : Site L, ∑ Z with x ∈ Z, ‖B Z - A Z‖ ≤ (L : ℝ) ^ 2 * (2 ^ (2 * ballCard R + 1) / 2 ^ p) := by
    refine (sum_le_sum fun x _ => sum_site_le hA hB hA' hB' h x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have h5 : (2 : ℝ) ≤ 2 ^ (2 * ballCard R + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))
  refine (add_le_add h3 h4).trans ?_
  rw [mul_div_assoc', ← add_div]
  gcongr
  rw [pow_succ _ (2 * ballCard R + 1)]
  nlinarith

/-- **The rounded interaction.** Rounding the local terms to `p ≥ 2 (2R+1)² + 1` binary digits increases the
bound for the norms at a site by at most one. -/
def roundedInteraction {R p : ℕ} {b : ℝ} (H : Interaction L 2 R b) (B : Finset (Site L) → Op (Site L) 2)
    (hB : ∀ Z, (B Z).IsHermitian) (hs : ∀ Z, SupportedOn Z (B Z)) (hr : ∀ Z, B Z ≠ 0 → DiamLE Z R)
    (hp : 2 * ballCard R + 1 ≤ p) (h : ∀ Z, IsRounding p (H.term Z) (B Z)) : Interaction L 2 R (b + 1) where
  term := B
  hermitian := hB
  support := hs
  range := hr
  strength x := by
    have h1 : ∑ Z with x ∈ Z, ‖B Z‖ ≤ ∑ Z with x ∈ Z, ‖H.term Z‖ + ∑ Z with x ∈ Z, ‖B Z - H.term Z‖ := by
      rw [← Finset.sum_add_distrib]
      refine sum_le_sum fun Z _ => ?_
      calc ‖B Z‖ = ‖H.term Z + (B Z - H.term Z)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    refine h1.trans (add_le_add (H.strength x) ((sum_site_le H.support hs H.range hr h x).trans ?_))
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hp)

end Torus

/-! ### Rounding the observable -/

section Observable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rounded observable, divided by `1 + 2^{k+1-p}` to make it a contraction. -/
def scaled (p k : ℕ) (O' : Op V 2) : Op V 2 := (((1 + 2 ^ (k + 1) / 2 ^ p : ℝ)⁻¹ : ℝ) : ℂ) • O'

variable {p k : ℕ} {O O' : Op V 2} {Z : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem isHermitian_scaled (h : O'.IsHermitian) : (scaled p k O').IsHermitian := by
  rw [Matrix.IsHermitian, scaled, conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

omit [Fintype V] [DecidableEq V] in
theorem supportedOn_scaled (h : SupportedOn Z O') : SupportedOn Z (scaled p k O') := h.smul _

theorem Rounding.norm_rounding_le (hO : SupportedOn Z O) (hO' : SupportedOn Z O') (hk : #Z ≤ k)
    (h : IsRounding p O O') : ‖O' - O‖ ≤ 2 ^ (k + 1) / 2 ^ p := by
  refine (norm_sub_le_of_isRounding hO hO' h).trans ?_
  gcongr
  norm_num

/-- **Eq. (67)** for the observable: the scaled rounded observable is a contraction. -/
theorem norm_scaled_le (hO : SupportedOn Z O) (hO' : SupportedOn Z O') (hk : #Z ≤ k) (h1 : ‖O‖ ≤ 1)
    (h : IsRounding p O O') : ‖scaled p k O'‖ ≤ 1 := by
  have h2 := norm_rounding_le hO hO' hk h
  have h3 : ‖O'‖ ≤ 1 + 2 ^ (k + 1) / 2 ^ p := by
    calc ‖O'‖ = ‖O + (O' - O)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  have h4 : (0 : ℝ) < 1 + 2 ^ (k + 1) / 2 ^ p := by positivity
  rw [scaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h4.le),
    inv_mul_le_one₀ h4]
  exact h3

/-- **Eq. (67)** for the observable: `‖Õ - O‖ ≤ 2^{k+2-p}`. -/
theorem norm_scaled_sub_le (hO : SupportedOn Z O) (hO' : SupportedOn Z O') (hk : #Z ≤ k) (h1 : ‖O‖ ≤ 1)
    (h : IsRounding p O O') : ‖scaled p k O' - O‖ ≤ 2 ^ (k + 2) / 2 ^ p := by
  have h2 := norm_rounding_le hO hO' hk h
  have h3 := norm_scaled_le hO hO' hk h1 h
  have h4 : (0 : ℝ) < 1 + 2 ^ (k + 1) / 2 ^ p := by positivity
  have h5 : O' = ((1 + 2 ^ (k + 1) / 2 ^ p : ℝ) : ℂ) • scaled p k O' := by
    rw [scaled, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h4.ne', Complex.ofReal_one, one_smul]
  have h6 : scaled p k O' - O = (O' - O) - ((2 ^ (k + 1) / 2 ^ p : ℝ) : ℂ) • scaled p k O' := by
    nth_rewrite 2 [h5]
    rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]
    abel
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h7 : (2 : ℝ) ^ (k + 1) / 2 ^ p * ‖scaled p k O'‖ ≤ 2 ^ (k + 1) / 2 ^ p :=
    mul_le_of_le_one_right (by positivity) h3
  refine (add_le_add h2 h7).trans (le_of_eq ?_)
  rw [pow_succ 2 (k + 1)]
  ring

end Observable

/-! ### The rounded dynamics of the spins -/

section Dynamics
variable {V : Type} [Fintype V] [DecidableEq V]

theorem Rounding.norm_pauliAt_le (q : V × Fin 3) : ‖(pauliAt q : Op V 2)‖ ≤ 1 := by
  have h : (pauliAt q : Op V 2) ∈ unitary (Op V 2) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, (pauliAt_isHermitian q).eq]
    exact ⟨pauliAt_mul_self q, pauliAt_mul_self q⟩
  exact (CStarRing.norm_of_mem_unitary h).le

/-- **Lemma 10** for the spins: `‖𝒬̃_T(O) - 𝒬_T(O)‖ ≤ C n T ‖K̃ - K‖ ‖O‖`. -/
theorem norm_heis_sub_heis_le {K K' : Op V 2} (hK : K.IsHermitian) (hK' : K'.IsHermitian) {T : ℝ} (hT : 0 ≤ T)
    (O : Op V 2) :
    ‖heis K' hK' T O - heis K hK T O‖ ≤
      6 * Gibbs.CKG.Modes.seedCost * Fintype.card V * T * ‖K' - K‖ * ‖O‖ := by
  have h := norm_flow_apply_sub_le (Gibbs.Energy.ofHermitian K' hK') (Gibbs.Energy.ofHermitian K hK)
    (P := pauliAt) pauliAt_isHermitian norm_pauliAt_le hT O
  rw [Gibbs.Energy.ofHermitian_mat, Gibbs.Energy.ofHermitian_mat] at h
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The distance of `𝒬̃_T(Õ)` to any number `μ`, in terms of the original dynamics and observable. -/
theorem norm_heis_sub_le_add {K K' : Op V 2} (hK : K.IsHermitian) (hK' : K'.IsHermitian) {T : ℝ} (hT : 0 ≤ T)
    {O : Op V 2} (hO : ‖O‖ ≤ 1) (O' : Op V 2) (μ : ℂ) :
    ‖heis K' hK' T O' - μ • 1‖ ≤ ‖heis K hK T O - μ • 1‖ + ‖O' - O‖ +
      6 * Gibbs.CKG.Modes.seedCost * Fintype.card V * T * ‖K' - K‖ := by
  have h1 : heis K' hK' T O' - μ • 1 = (heis K hK T O - μ • 1) + heis K' hK' T (O' - O) +
      (heis K' hK' T O - heis K hK T O) := by
    rw [map_sub]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · exact (thermalMap_heis K' hK' hT).norm_apply_le _
  · refine (norm_heis_sub_heis_le hK hK' hT O).trans (mul_le_of_le_one_right ?_ hO)
    have := Gibbs.CKG.Modes.seedCost_pos
    positivity

end Dynamics

/-! ### The number of digits -/

section Input

theorem Rounding.precision_aux {c M n K T ε P : ℝ} (hM : 0 ≤ c * M) (hn : 1 ≤ n) (hK : 1 ≤ K) (hT : 0 ≤ T)
    (hP : 0 < P) (h1 : 256 * (K * (n ^ 2 * (1 + T))) ≤ ε * P)
    (h2 : 384 * (c * M) * (K * (n ^ 2 * (1 + T))) ≤ ε * P) :
    K * 2 ^ 2 / P + 6 * c * n * T * (M * n / P) ≤ ε / 32 := by
  have h3 : K * 2 ^ 2 / P + 6 * c * n * T * (M * n / P) = (4 * K + 6 * (c * M) * (n ^ 2 * T)) / P := by ring
  rw [h3, div_le_iff₀ hP]
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h4 : 1 ≤ n ^ 2 * (1 + T) := one_le_mul_of_one_le_of_one_le hn2 (by linarith)
  have h5 : K ≤ K * (n ^ 2 * (1 + T)) := le_mul_of_one_le_right (by linarith) h4
  have h6 : n ^ 2 * T ≤ K * (n ^ 2 * (1 + T)) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
      (le_mul_of_one_le_left (by linarith) hK)
  have h7 := mul_le_mul_of_nonneg_left h6 hM
  linarith

/-- **Appendix A.** There is a constant `C`, which depends only on the range `R`, with the following
property. Let `H` be an interaction on the torus with `n = L²` sites, with the inverse temperature included
and the bound `b` for the norms at a site. Let `O` be a contraction on at most `k` sites. Round the local
terms `K_Z` and `O` to `p` binary digits, with `2^p ≥ 2^k C n² (1 + T) / ε`, so that they stay supported on
the same sets and the terms stay Hermitian. Then the rounded terms `B` form an interaction with the bound
`b + 1`, the scaled rounded observable `Õ` is a contraction, and `‖𝒬̃_T(Õ) - μ‖ ≤ ‖𝒬_T(O) - μ‖ + ε / 32`
for every number `μ`. -/
theorem exists_input_precision (R : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (b : ℝ)
    (H : Interaction L 2 R b) (B : Finset (Site L) → Op (Site L) 2) (p k : ℕ) (Z : Finset (Site L))
    (O O' : Op (Site L) 2) (T ε : ℝ),
    (∀ Y, (B Y).IsHermitian) → (∀ Y, SupportedOn Y (B Y)) → (∀ Y, B Y ≠ 0 → DiamLE Y R) →
    (∀ Y, IsRounding p (H.term Y) (B Y)) →
    SupportedOn Z O → SupportedOn Z O' → #Z ≤ k → ‖O‖ ≤ 1 → IsRounding p O O' →
    0 ≤ T → 0 < ε → ε ≤ 1 → 2 ^ k * (C * ((L : ℝ) ^ 2) ^ 2 * (1 + T) / ε) ≤ 2 ^ p →
    ∃ H' : Interaction L 2 R (b + 1), H'.term = B ∧ ‖scaled p k O'‖ ≤ 1 ∧
      ∀ (hK : H.energy.IsHermitian) (hK' : H'.energy.IsHermitian) (μ : ℂ),
        ‖heis H'.energy hK' T (scaled p k O') - μ • 1‖ ≤ ‖heis H.energy hK T O - μ • 1‖ + ε / 32 := by
  have hc0 : 0 < Gibbs.CKG.Modes.seedCost := Gibbs.CKG.Modes.seedCost_pos
  set c := Gibbs.CKG.Modes.seedCost with hc
  set M : ℝ := 2 ^ (2 * ballCard R + 2) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  refine ⟨256 * M + 384 * (c * M), by positivity, ?_⟩
  intro L _ b H B p k Z O O' T ε hB hs hr hH hO hO' hk h1 hOr hT hε hε1 hp
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hcM : 0 ≤ c * M := by positivity
  have hX : 0 ≤ (2 : ℝ) ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T)) := by positivity
  have hp' : (256 * M + 384 * (c * M)) * (2 ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T))) ≤ ε * 2 ^ p := by
    rw [mul_div_assoc', div_le_iff₀ hε] at hp
    linarith
  have hp1 : 256 * M * (2 ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T))) ≤ ε * 2 ^ p := by
    nlinarith [mul_nonneg hcM hX]
  have hp2 : 384 * (c * M) * (2 ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T))) ≤ ε * 2 ^ p := by
    nlinarith [mul_nonneg (zero_le_one.trans hM1) hX]
  have hpR : 2 * ballCard R + 1 ≤ p := by
    have h2 : M ≤ 2 ^ p := by
      have h3 : 1 ≤ (2 : ℝ) ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T)) :=
        one_le_mul_of_one_le_of_one_le hk1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (by linarith))
      have h4 : M ≤ 256 * M * (2 ^ k * (((L : ℝ) ^ 2) ^ 2 * (1 + T))) := by nlinarith
      exact h4.trans (hp1.trans (mul_le_of_le_one_left hP.le hε1))
    have h3 := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).mp h2
    omega
  refine ⟨roundedInteraction H B hB hs hr hpR hH, rfl, norm_scaled_le hO hO' hk h1 hOr, fun hK hK' μ => ?_⟩
  refine (norm_heis_sub_le_add hK hK' hT h1 _ μ).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h2 := norm_scaled_sub_le hO hO' hk h1 hOr
  have h3 := norm_sum_sub_le H.support hs H.range hr hH
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h4 : 6 * c * (Fintype.card (Site L) : ℝ) * T *
        ‖(roundedInteraction H B hB hs hr hpR hH).energy - H.energy‖ ≤
      6 * c * (L : ℝ) ^ 2 * T * (M * (L : ℝ) ^ 2 / 2 ^ p) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (add_le_add h2 h4).trans ?_
  rw [pow_add 2 k 2]
  refine precision_aux hcM hL hk1 hT hP ?_ hp2
  refine le_trans ?_ hp1
  nlinarith

/-- **Eq. (7).** The number of binary digits `p_in = k + ⌈log₂ (C (1 + b) n³ (1 + T) / ε)⌉`. -/
def inputBits (C b n T ε : ℝ) (k : ℕ) : ℕ := k + ⌈Real.logb 2 (C * (1 + b) * n ^ 3 * (1 + T) / ε)⌉₊

/-- The number of digits in Eq. (7) satisfies the condition of `exists_input_precision`. -/
theorem two_pow_inputBits {C b n T ε : ℝ} (k : ℕ) (hC : 0 < C) (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : 0 ≤ T)
    (hε : 0 < ε) : 2 ^ k * (C * n ^ 2 * (1 + T) / ε) ≤ 2 ^ inputBits C b n T ε k := by
  rw [inputBits, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hX : 0 < C * (1 + b) * n ^ 3 * (1 + T) / ε := by positivity
  have h1 : C * n ^ 2 * (1 + T) / ε ≤ C * (1 + b) * n ^ 3 * (1 + T) / ε := by
    have h2 : C * n ^ 2 ≤ C * (1 + b) * n ^ 3 :=
      mul_le_mul (le_mul_of_one_le_right hC.le (by linarith)) (pow_le_pow_right₀ hn (by norm_num))
        (by positivity) (by positivity)
    gcongr
  refine h1.trans ?_
  calc C * (1 + b) * n ^ 3 * (1 + T) / ε = (2 : ℝ) ^ Real.logb 2 (C * (1 + b) * n ^ 3 * (1 + T) / ε) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hX).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (C * (1 + b) * n ^ 3 * (1 + T) / ε)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

/-- **Lemma 1 for the rounded dynamics.** Let `K'` and `O'` be the rounded energy and the scaled observable,
and suppose that `‖𝒬_T(O) - μ‖ ≤ ε / 8` for the original data. The measurement and Eq. (16) refer to the
rounded energy. Then the bound of Lemma 1 holds with `a = 5 ε / 32` and the original center `μ`. -/
theorem Measurement.abs_mean_sq_mul_le_rounded {V : Type} [Fintype V] [DecidableEq V] {I 𝒜 : Type*}
    [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement (Word V 2) I 𝒜)
    {K K' O O' : Op V 2} (hK : K.IsHermitian) (hK' : K'.IsHermitian) {T ε μ A : ℝ} (hT : 0 ≤ T)
    (hO' : ‖O'‖ ≤ 1)
    (h : ‖heis K' hK' T O' - (μ : ℂ) • 1‖ ≤ ‖heis K hK T O - (μ : ℂ) • 1‖ + ε / 32)
    (hμ : ‖heis K hK T O - (μ : ℂ) • 1‖ ≤ ε / 8)
    (hA : ℳ.Comparison (Gibbs.Energy.ofHermitian K' hK') (heis K' hK' T) A) (f : (I → 𝒜) → ℝ)
    (hf : mean (ℳ.law (Gibbs.Energy.ofHermitian K' hK')) (fun z => f z ^ 2) = 1) :
    |mean (ℳ.law (Gibbs.Energy.ofHermitian K' hK')) fun z => f z ^ 2 *
        ((trace (ℳ.branch (Gibbs.Energy.ofHermitian K' hK') z * O')).re - μ)| ≤
      5 * ε / 32 + √(32 * A * dirichlet (ℳ.law (Gibbs.Energy.ofHermitian K' hK')) f) :=
  ℳ.abs_mean_sq_mul_le_of_thermalMap _ (thermalMap_heis K' hK' hT) hO' (h.trans (by linarith)) hA hf

end Input

end LocalExpectations
