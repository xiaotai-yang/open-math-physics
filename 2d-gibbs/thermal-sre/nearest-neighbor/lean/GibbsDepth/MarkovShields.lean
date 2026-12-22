import GibbsDepth.SeparationTwoScale
import GibbsDepth.CopyMeasurement
import GibbsDepth.OrderCriterion

/-!
# Shielding measurements from Markov bounds (Sections 10.4, 10.5, 14.4 and 14.6)

The separation theorems in `GibbsDepth.Separation` and `GibbsDepth.SeparationTwoScale` assume that certain
measurements shield a region: `Reg.Shielded` and `Reg.Shielded₂`. This file derives these measurements from
bounds for `Reg.bufferInfo σ N N' = I(N : N'ᶜ | N' \ N)` with nested regions `N ⊆ N'`. After this only such
Markov bounds have to be checked for the concrete Hamiltonians.

## Main results

* `Reg.shielded_of_bufferInfo`, one scale: if `bufferInfo σ X Q ≤ ε`, then a measurement of the copies of `Q`
  leaves at most the information `100 Λ³ ε^{1/2000}` between `X` and the paired complement of `Q`. This is
  Eq. (207) with the vector error from Eq. (153). Here `Λ` bounds the log dimension of all sites.
* `Reg.shielded₂_of_bufferInfo`, two scales: let `N 0 ⊆ … ⊆ N 4` have the error `ε` for all sites, and the
  error `ε'` if the near sites are moved into the conditioner. Then one measurement of the copies of `N 4`
  leaves at most `1000 Λ₀² (1 + log Λ) ε^{1/14000} + 1000 Λ³ ε'^{1/14000}` for `N 0`, and at most
  `100 Λ³ ε'^{1/2000}` for its far part. This is Eq. (213). The number `Λ₀` bounds the log dimension of the
  near sites. The size `Λ` of the whole system enters the coefficient of `ε` only through its logarithm.
* `Sectors.MarkovOne` and `pressure_le_of_markovOne`: the separation theorem with one scale and Markov
  hypotheses only. The error is `1000 Λ⁴ (ε₀^{1/8000} + 2⁻ⁿ + H₀^{-1/8000})`.
* `Sectors.MarkovTwo` and `pressure_le_of_markovTwo`: the same with two scales. The structure lists all Markov
  bounds that are needed, with the two error levels. The nested regions for the measurement in the step `k` of
  the sweep are `Sectors.detector`, those for the privacy of the overlap are for example `Sectors.memory`.
* `SweepLevels.StepGap` lists the gaps between the edges of all regions of one step. They are at least
  `2 / (3 n)` for `n` equal steps (`stepGap_uniform`), and at least `1 / (3 n₁)` and `1 / (3 n₂)` in the two
  groups of Section 14.6 (`stepGap_twoGroups_first`, `stepGap_twoGroups_second`).
* `Sectors.MarkovOne.of_gaps` and `Sectors.MarkovTwo.of_gaps`: it is enough to know the Markov bounds for the
  whole overlap, and for all nested regions of one sector with a given level gap (`Sectors.Gap`).
  `pressure_le_of_gaps_uniform` and `pressure_le_of_gaps_twoGroups` are the separation theorems in this form.

The errors may have any size. For large errors the bounds are trivial, so no assumption `ε ≤ 1` is needed.

## The proof

* The vector error of the isometry (204) is a sum over the sites of the protected region. Sites with one
  letter are left out (`core`), so the number of sites is bounded by the log dimension. The near sites come
  first in the list (`exists_isometry_two`). For the later terms the conditioner contains all near sites, so
  these terms see only the error `ε'`.
* The sample counts are powers of `⌊ε^{-3/10000}⌋`, see `rate` and `count`. If this number is not large
  compared with `Λ`, then the bounds are trivial, and nothing is measured.
* With two scales the memory is `N 1`, and the belts of Eq. (209) are `N (j + 1) \ N j` for `j = 1, 2, 3`. The
  three paired bounds are cases of `Separation.cmi_canonical_buffer_le'`. If `ε` is large and `ε'` is small,
  then the far sites are protected with one scale, and the near sites have the trivial bound.
* The case of a vanishing error needs a compactness argument, `exists_measurement_of_forall`. By
  Carathéodory's theorem a bounded number of outcomes suffices, and the mean information is a continuous
  function of the effects.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace MarkovShields
open Reg Registers PairedInformation Separation

/-! ### The mean information after a measurement -/

section InfoAfter
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A A' C D E : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
  {M : κ → Matrix (Part R D) (Part R D) ℂ}

/-- The mean information is at most twice the log dimension of an end. -/
theorem infoAfter_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (A C : Finset ι) :
    infoAfter D M ρ A C ≤ 2 * ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  have h : ∀ a ∈ (univ : Finset κ), outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C ≤
      outcomeProb D M a ρ * (2 * ∑ i ∈ A, Real.log (Fintype.card (R i))) := fun a _ => by
    by_cases h0 : outcomeProb D M a ρ = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (mi_le (isDensity_outcomeState hρ h0) A C)
        (outcomeProb_nonneg hρ M a)
  refine (sum_le_sum h).trans_eq ?_
  rw [← sum_mul, sum_outcomeProb hρ hM, one_mul]

/-- Further registers at an end cost at most twice their log dimension. -/
theorem infoAfter_union_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (A E C : Finset ι) :
    infoAfter D M ρ (A ∪ E) C ≤ infoAfter D M ρ A C + 2 * ∑ i ∈ E, Real.log (Fintype.card (R i)) := by
  have h : ∀ a ∈ (univ : Finset κ), outcomeProb D M a ρ * mi (outcomeState D M a ρ) (A ∪ E) C ≤
      outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C +
        outcomeProb D M a ρ * (2 * ∑ i ∈ E, Real.log (Fintype.card (R i))) := fun a _ => by
    by_cases h0 : outcomeProb D M a ρ = 0
    · rw [h0, zero_mul, zero_mul, zero_mul, zero_add]
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (outcomeProb_nonneg hρ M a)
      rw [mi_chain_left]
      exact add_le_add_right (cmi_le (isDensity_outcomeState hρ h0) E C A) _
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, sum_outcomeProb hρ hM, one_mul]
  rfl

/-- Registers with a one-point basis can be added to an end or taken out of it. -/
theorem infoAfter_congr_trivial (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (h : ∀ i, 2 ≤ Fintype.card (R i) → (i ∈ A ↔ i ∈ A')) (C : Finset ι) :
    infoAfter D M ρ A C = infoAfter D M ρ A' C := by
  refine sum_congr rfl fun a _ => ?_
  by_cases h0 : outcomeProb D M a ρ = 0
  · rw [h0, zero_mul, zero_mul]
  · have hd := isDensity_outcomeState hρ h0
    rw [mi_eq_cmi hd, mi_eq_cmi hd, cmi_congr_trivial hd h fun _ _ => Iff.rfl]

end InfoAfter

/-! ### Regions with a bound for the buffered information -/

section Buffer
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {σ : Matrix (Joint R) (Joint R) ℂ} {N N' Nr : Finset ι}

/-- The near registers contribute at most twice their log dimension to the buffered information. -/
theorem bufferInfo_le_add (hσ : IsDensity σ) (Nr : Finset ι) (h : N ⊆ N') :
    bufferInfo σ N N' ≤ bufferInfo σ (N \ Nr) N' + 2 * ∑ i ∈ Nr, Real.log (Fintype.card (R i)) := by
  have e1 : N = N ∩ Nr ∪ N \ Nr := by
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have e2 : N' \ N ∪ N ∩ Nr = N' \ (N \ Nr) := by
    ext i
    have := @h i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have h1 : bufferInfo σ N N' = cmi σ (N ∩ Nr) N'ᶜ (N' \ N) + bufferInfo σ (N \ Nr) N' := by
    rw [bufferInfo, bufferInfo, ← e2, ← cmi_chain_left, ← e1]
  have h2 := cmi_le hσ (N ∩ Nr) N'ᶜ (N' \ N)
  have h3 : ∑ i ∈ N ∩ Nr, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ Nr, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => log_card_nonneg i
  rw [h1]
  linarith

end Buffer

/-! ### The isometry for a protected region -/

section Isometry
variable {W : Type} [Fintype W] [DecidableEq W] {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {σ : Matrix (Joint S) (Joint S) ℂ} {Q X Nr : Finset W}

/-- The sites of `X` with at least two letters. -/
def core (S : W → Type) [∀ x, Fintype (S x)] (X : Finset W) : Finset W := {x ∈ X | 2 ≤ Fintype.card (S x)}

theorem core_subset (X : Finset W) : core S X ⊆ X := filter_subset _ _

theorem core_mono {X Y : Finset W} (h : X ⊆ Y) : core S X ⊆ core S Y := filter_subset_filter _ h

theorem mem_core_iff {X : Finset W} {x : W} (hx : 2 ≤ Fintype.card (S x)) : x ∈ X ↔ x ∈ core S X := by
  simp [core, hx]

theorem sum_core_le (X : Finset W) :
    ∑ x ∈ core S X, Real.log (Fintype.card (S x)) ≤ ∑ x ∈ X, Real.log (Fintype.card (S x)) :=
  sum_le_sum_of_subset_of_nonneg (core_subset X) fun x _ _ => log_card_nonneg x

theorem card_core_le {c : ℝ} (h : ∑ x ∈ X, Real.log (Fintype.card (S x)) ≤ c) :
    ((core S X).card : ℝ) ≤ 2 * c := by
  have h1 := card_le_two_mul (R := S) (core S X) fun x hx => (mem_filter.mp hx).2
  have h2 := sum_core_le (S := S) X
  linarith

/-- **The vector error of Section 10.4 for a protected region `X` with near and far sites.** The near sites
are moved first. They see the error `ε`, and the far sites only the error `ε'`. Sites with one letter are left
out, so the number of sites is bounded by the log dimension. -/
theorem exists_isometry_two (hσ : IsDensity σ) (hX : X ⊆ Q) {Λ Λ₀ ε ε' : ℝ} (h1 : 1 ≤ Λ₀)
    (hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀) (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ)
    (hL₀ : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (hε : bufferInfo σ X Q ≤ ε) (hε' : bufferInfo σ (X \ Nr) Q ≤ ε') :
    ∃ V : Matrix (Part S (Q \ core S X) × (Part S Qᶜ × Part S Qᶜ)) (Part S (Q \ core S X)) ℂ, Vᴴ * V = 1 ∧
      vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V * rootOf (marg Q σ))) ≤
        44 * Λ₀ ^ 2 * ε ^ (1 / 3 : ℝ) + 44 * Λ₀ * Λ * ε' ^ (1 / 3 : ℝ) := by
  have hε0 : 0 ≤ ε := (bufferInfo_nonneg hσ hX).trans hε
  have hε0' : 0 ≤ ε' := (bufferInfo_nonneg hσ (sdiff_subset.trans hX)).trans hε'
  set P := core S (X ∩ Nr) with hP
  set F := core S (X \ Nr) with hF
  set l := P.toList ++ F.toList with hl
  set A := core S X with hA
  have hAX : A ⊆ X := core_subset X
  have hlA : l.toFinset = A := by
    rw [hl, List.toFinset_append, toList_toFinset, toList_toFinset]
    ext x
    simp only [hA, hP, hF, core, mem_union, mem_filter, mem_inter, mem_sdiff]
    tauto
  have hnd : l.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    have h2 := mem_inter.mp (core_subset _ (mem_toList.mp ha))
    have h3 := mem_sdiff.mp (core_subset _ (mem_toList.mp hb))
    exact h3.2 h2.2
  have hbuf : ∀ j, bufferAt (Q \ A) l j = Q \ endAt l j := by
    intro j
    have h1 := endAt_union_bufferAt l (Q \ A) j
    rw [hlA, union_sdiff_of_subset (hAX.trans hX)] at h1
    refine Eq.symm (Eq.trans (congrArg (· \ endAt l j) h1.symm) ?_)
    exact union_sdiff_cancel_left (disjoint_endAt_bufferAt hnd (hlA ▸ disjoint_sdiff) j)
  have hend : ∀ j, endAt l j ⊆ X := fun j => (endAt_subset l j).trans (hlA ▸ hAX)
  have hfar : ∀ j, P.card ≤ j → endAt l j ⊆ X \ Nr := by
    intro j hj i hi
    rw [endAt, hl, List.drop_append, List.drop_eq_nil_of_le (by rwa [length_toList]), List.nil_append,
      List.mem_toFinset] at hi
    exact core_subset _ (mem_toList.mp (List.mem_of_mem_drop hi))
  obtain ⟨V, hV, k⟩ := exists_isometry_vnorm_le hσ hnd hlA (hAX.trans hX) (D := 1 + Λ₀)
    fun i _ => by linarith [hD i]
  refine ⟨V, hV, k.trans ?_⟩
  have h0 : ∀ j, 0 ≤ cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) := fun j =>
    cmi_nonneg hσ (disjoint_compl_right.mono_left ((hend j).trans hX)) _
  have r1 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0 _
  have r2 : 0 ≤ ε' ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0' _
  have h := sum_Ico_le_two (a := fun j => cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ))
    (n := l.length) (p := P.card) r1 r2
    (fun j _ => Real.rpow_le_rpow (h0 j) (by
      rw [hbuf]
      exact (bufferInfo_mono hσ (hend j) hX).trans hε) (by norm_num))
    (fun j _ hj => Real.rpow_le_rpow (h0 j) (by
      rw [hbuf]
      exact (bufferInfo_mono hσ (hfar j hj) (sdiff_subset.trans hX)).trans hε') (by norm_num)) 0
  rw [range_eq_Ico]
  have hp : (P.card : ℝ) ≤ 2 * Λ₀ := by
    refine card_core_le ((sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => ?_).trans hL₀)
    exact log_card_nonneg i
  have hq : (l.length : ℝ) ≤ 2 * Λ := by
    have h2 : (l.length : ℝ) = (A.card : ℝ) := by
      rw [← hlA, List.toFinset_card_of_nodup hnd]
    rw [h2]
    refine card_core_le ((sum_le_sum_of_subset_of_nonneg (subset_univ X) fun i _ _ => ?_).trans hL)
    exact log_card_nonneg i
  have h3 : (if 0 < P.card then (P.card : ℝ) * ε ^ (1 / 3 : ℝ) else 0) ≤ 2 * Λ₀ * ε ^ (1 / 3 : ℝ) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right hp r1
    · positivity
  have hq0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hΛ : 0 ≤ Λ := by linarith
  calc 11 * (1 + Λ₀) * ∑ j ∈ Ico 0 l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ)
      ≤ 11 * (Λ₀ + Λ₀) * (2 * Λ₀ * ε ^ (1 / 3 : ℝ) + 2 * Λ * ε' ^ (1 / 3 : ℝ)) := by
        have h4 : ∑ j ∈ Ico 0 l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ) ≤
            2 * Λ₀ * ε ^ (1 / 3 : ℝ) + 2 * Λ * ε' ^ (1 / 3 : ℝ) :=
          h.trans (add_le_add h3 (mul_le_mul_of_nonneg_right hq r2))
        have h5 : 0 ≤ ∑ j ∈ Ico 0 l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ) :=
          sum_nonneg fun j _ => Real.rpow_nonneg (h0 j) _
        gcongr
    _ = _ := by ring

end Isometry

/-! ### Bounds for all positive errors give the bound in the limit -/

section Entropy
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

/-- The entropy is continuous on bounded sets of positive semidefinite matrices. -/
theorem continuousOn_ent (c : ℝ) : ContinuousOn (ent (n := n)) {ρ | ρ.PosSemidef ∧ ‖ρ‖ ≤ c} := by
  have h1 : Set.EqOn (ent (n := n)) (fun ρ => (cfc Real.negMulLog ρ).trace.re)
      {ρ | ρ.PosSemidef ∧ ‖ρ‖ ≤ c} := fun ρ hρ => by
    dsimp only
    rw [ent_eq_sum hρ.1, trace_cfc hρ.1.1, Complex.re_sum]
    rfl
  refine ContinuousOn.congr ?_ h1
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  have h2 := continuousOn_cfc (Matrix n n ℂ) (p := IsSelfAdjoint) (isCompact_Icc (a := -c) (b := c))
    Real.negMulLog Real.continuous_negMulLog.continuousOn
  have h3 : {ρ : Matrix n n ℂ | ρ.PosSemidef ∧ ‖ρ‖ ≤ c} ⊆
      {ρ | IsSelfAdjoint ρ ∧ spectrum ℝ ρ ⊆ Set.Icc (-c) c} := by
    refine fun ρ hρ => ⟨hρ.1.1.isSelfAdjoint, fun x hx => ?_⟩
    rcases isEmpty_or_nonempty n with h | h
    · exact absurd hx (by simp [spectrum.of_subsingleton])
    · have := spectrum.norm_le_norm_of_mem hx
      rw [Real.norm_eq_abs] at this
      exact abs_le.mp (this.trans hρ.2)
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn (h2.mono h3))

/-- The entropy of a multiple of a positive semidefinite matrix. -/
theorem ent_smul_psd {T : Matrix n n ℂ} (hT : T.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ent ((c : ℂ) • T) = c * ent T + Real.negMulLog c * T.trace.re := by
  obtain ⟨U, hU, hd⟩ := exists_diag hT.1
  rw [ent_eq_of_diag (d := fun i => c * hT.1.eigenvalues i) hU
    (fun i => mul_nonneg hc (hT.eigenvalues_nonneg i)) ?_, ent_eq_sum hT, trace_eq_sum hT.1]
  · simp only [Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  · conv_lhs => rw [hd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    ext i
    simp

end Entropy

section Gain
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A C D T : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
  {E : Matrix (Part R D) (Part R D) ℂ}

/-- The contribution of an outcome with the effect `E` to the mean information between `A` and `C`. -/
def gain (ρ : Matrix (Joint R) (Joint R) ℂ) (D A C : Finset ι) (E : Matrix (Part R D) (Part R D) ℂ) : ℝ :=
  ent (marg A (ρ * place D E)) + ent (marg C (ρ * place D E)) - ent (marg (A ∪ C) (ρ * place D E)) -
    Real.negMulLog (ρ * place D E).trace.re

theorem exists_gram (hE : E.PosSemidef) : ∃ N : Matrix (Part R D) (Part R D) ℂ, Nᴴ * N = E :=
  ⟨rootOf E, by rw [(rootOf_isHermitian E).eq, rootOf_mul_self hE]⟩

theorem marg_effect_posSemidef (hρ : IsDensity ρ) (hE : E.PosSemidef) (hd : Disjoint T D) :
    (marg T (ρ * place D E)).PosSemidef := by
  obtain ⟨N, rfl⟩ := exists_gram hE
  rw [← ManyReceivers.marg_conj_of_disjoint hd]
  exact marg_posSemidef T (hρ.psd.mul_mul_conjTranspose_same _)

/-- The contribution of an outcome depends only on the effect. -/
theorem outcome_mul_mi (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ) (hA : Disjoint A D)
    (hC : Disjoint C D) (a : κ) :
    outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C = gain ρ D A C ((M a)ᴴ * M a) := by
  have h1 : ∀ T, Disjoint T D → ent (marg T (ρ * place D ((M a)ᴴ * M a))) =
      outcomeProb D M a ρ * H (outcomeState D M a ρ) T + Real.negMulLog (outcomeProb D M a ρ) := by
    intro T hT
    rw [← ManyReceivers.marg_conj_of_disjoint hT, ← outcomeProb_smul_outcomeState hρ]
    exact (ent_marg_smul (outcomeProb_nonneg hρ M) (fun a ha => isDensity_outcomeState hρ ha) T a).2
  have h2 : (ρ * place D ((M a)ᴴ * M a)).trace.re = outcomeProb D M a ρ := by
    rw [outcomeProb, Matrix.mul_assoc, trace_mul_comm (place D (M a)), Matrix.mul_assoc, map_mul,
      place_conjTranspose]
  rw [gain, h1 A hA, h1 C hC, h1 _ (disjoint_union_left.mpr ⟨hA, hC⟩), h2, mi]
  ring

theorem infoAfter_eq_sum_gain [Fintype κ] (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (hA : Disjoint A D) (hC : Disjoint C D) :
    infoAfter D M ρ A C = ∑ a, gain ρ D A C ((M a)ᴴ * M a) :=
  sum_congr rfl fun a _ => outcome_mul_mi hρ M hA hC a

theorem gain_smul (hρ : IsDensity ρ) (hE : E.PosSemidef) (hA : Disjoint A D) (hC : Disjoint C D) {c : ℝ}
    (hc : 0 ≤ c) : gain ρ D A C ((c : ℂ) • E) = c * gain ρ D A C E := by
  have h1 : ρ * place D ((c : ℂ) • E) = (c : ℂ) • (ρ * place D E) := by
    rw [map_smul, Matrix.mul_smul]
  have h2 : ∀ T, Disjoint T D → ent (marg T (ρ * place D ((c : ℂ) • E))) =
      c * ent (marg T (ρ * place D E)) + Real.negMulLog c * (ρ * place D E).trace.re := by
    intro T hT
    rw [h1, map_smul, ent_smul_psd (marg_effect_posSemidef hρ hE hT) hc, trace_marg]
  rw [gain, h2 A hA, h2 C hC, h2 _ (disjoint_union_left.mpr ⟨hA, hC⟩), h1, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Real.negMulLog_mul, gain]
  ring

theorem continuousOn_gain (hρ : IsDensity ρ) (hA : Disjoint A D) (hC : Disjoint C D) :
    ContinuousOn (gain ρ D A C) (OrderCriterion.densities (Part R D)) := by
  have hl : Continuous fun E : Matrix (Part R D) (Part R D) ℂ => ρ * place D E := by
    have h1 : Continuous (place (R := R) D) :=
      (place (R := R) D).toAlgHom.toLinearMap.continuous_of_finiteDimensional
    exact continuous_const.mul h1
  have h : ∀ T, Disjoint T D → ContinuousOn (fun E : Matrix (Part R D) (Part R D) ℂ =>
      ent (marg T (ρ * place D E))) (OrderCriterion.densities (Part R D)) := by
    intro T hT
    have h1 : Continuous fun E : Matrix (Part R D) (Part R D) ℂ => marg T (ρ * place D E) :=
      (LinearMap.continuous_of_finiteDimensional (marg (R := R) T)).comp hl
    obtain ⟨c, hc⟩ := OrderCriterion.isCompact_densities.exists_bound_of_continuousOn
      (f := fun E : Matrix (Part R D) (Part R D) ℂ => marg T (ρ * place D E)) h1.continuousOn
    exact (continuousOn_ent c).comp h1.continuousOn fun E hE =>
      ⟨marg_effect_posSemidef hρ hE.1 hT, hc E hE⟩
  refine ((h A hA).add (h C hC)).sub (h _ (disjoint_union_left.mpr ⟨hA, hC⟩)) |>.sub ?_
  exact (Real.continuous_negMulLog.comp (Complex.continuous_re.comp hl.matrix_trace)).continuousOn

end Gain

section Closed
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A A' C D : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- **Attained bounds.** Suppose that for all `δ > 0` some measurement of `D` makes the mean information of
`A` and of `A'` at most `e + δ` and `e' + δ`. Then some measurement attains `e` and `e'`. By Carathéodory's
theorem a bounded number of outcomes suffices, and the measurements with so many outcomes form a compact
set. -/
theorem exists_measurement_of_forall (hρ : IsDensity ρ) (hA : Disjoint A D) (hA' : Disjoint A' D)
    (hC : Disjoint C D) {e e' : ℝ}
    (h : ∀ δ > 0, ∃ (κ : Type) (_ : Fintype κ) (M : κ → Matrix (Part R D) (Part R D) ℂ),
      ∑ a, (M a)ᴴ * M a = 1 ∧ infoAfter D M ρ A C ≤ e + δ ∧ infoAfter D M ρ A' C ≤ e' + δ) :
    ∃ (κ : Type) (_ : Fintype κ) (M : κ → Matrix (Part R D) (Part R D) ℂ),
      ∑ a, (M a)ᴴ * M a = 1 ∧ infoAfter D M ρ A C ≤ e ∧ infoAfter D M ρ A' C ≤ e' := by
  haveI : Nonempty (Part R D) := hρ.nonempty_part D
  set d : ℝ := (Fintype.card (Part R D) : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set s : Set (Matrix (Part R D) (Part R D) ℂ × ℝ × ℝ) :=
    (fun E => (E, gain ρ D A C E, gain ρ D A' C E)) '' OrderCriterion.densities (Part R D) with hs
  have hsc : IsCompact s := OrderCriterion.isCompact_densities.image_of_continuousOn
    (continuousOn_id.prodMk ((continuousOn_gain hρ hA hC).prodMk (continuousOn_gain hρ hA' hC)))
  have hK := OrderCriterion.isCompact_convexHull hsc
  -- the point of a measurement
  have key : ∀ δ > 0, ∃ q ∈ convexHull ℝ s, q.1 = ((d⁻¹ : ℝ) : ℂ) • (1 : Matrix (Part R D) (Part R D) ℂ) ∧
      q.2.1 ≤ (e + δ) / d ∧ q.2.2 ≤ (e' + δ) / d := by
    intro δ hδ
    obtain ⟨κ, _, M, hM, h1, h2⟩ := h δ hδ
    obtain ⟨P₀, hP₀, -⟩ := OrderCriterion.exists_posDef_density (n := Part R D)
    set E : κ → Matrix (Part R D) (Part R D) ℂ := fun a => (M a)ᴴ * M a with hE
    have hEp : ∀ a, (E a).PosSemidef := fun a => posSemidef_conjTranspose_mul_self _
    set t : κ → ℝ := fun a => (E a).trace.re with ht
    have ht0 : ∀ a, 0 ≤ t a := fun a => (Complex.nonneg_iff.mp (hEp a).trace_nonneg).1
    have htr : ∀ a, (E a).trace = (t a : ℂ) := fun a =>
      Complex.ext rfl (Complex.nonneg_iff.mp (hEp a).trace_nonneg).2.symm
    have htz : ∀ a, t a = 0 → E a = 0 := fun a h0 =>
      (hEp a).trace_eq_zero_iff.mp (by rw [htr, h0, Complex.ofReal_zero])
    have hts : ∑ a, t a = d := by
      have h3 := congrArg (fun X => (trace X).re) hM
      simp only [trace_sum, trace_one, Complex.re_sum, Complex.natCast_re] at h3
      exact h3
    set F : κ → Matrix (Part R D) (Part R D) ℂ := fun a =>
      if t a = 0 then P₀ else (((t a)⁻¹ : ℝ) : ℂ) • E a with hF
    have hFd : ∀ a, F a ∈ OrderCriterion.densities (Part R D) := fun a => by
      simp only [hF]
      split_ifs with h0
      · exact hP₀
      · refine ⟨posSemidef_smul_nonneg (hEp a) (inv_nonneg.mpr (ht0 a)), ?_⟩
        rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0, Complex.ofReal_one]
    have hEF : ∀ a, E a = ((t a : ℝ) : ℂ) • F a := fun a => by
      simp only [hF]
      split_ifs with h0
      · rw [h0, Complex.ofReal_zero, zero_smul, htz a h0]
      · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
    have hg : ∀ {B : Finset ι}, Disjoint B D → infoAfter D M ρ B C = ∑ a, t a * gain ρ D B C (F a) := by
      intro B hB
      rw [infoAfter_eq_sum_gain hρ M hB hC]
      refine sum_congr rfl fun a _ => ?_
      change gain ρ D B C (E a) = _
      rw [hEF, gain_smul hρ (hFd a).1 hB hC (ht0 a)]
    refine ⟨∑ a, (t a / d) • (F a, gain ρ D A C (F a), gain ρ D A' C (F a)), ?_, ?_, ?_, ?_⟩
    · refine mem_convexHull_of_exists_fintype (fun a => t a / d) _ (fun a => div_nonneg (ht0 a) hd0.le) ?_
        (fun a => ⟨F a, hFd a, rfl⟩) rfl
      rw [← sum_div, hts, div_self hd0.ne']
    · rw [Prod.fst_sum]
      have h3 : ∀ a, ((t a / d) • (F a, gain ρ D A C (F a), gain ρ D A' C (F a))).1 =
          ((d⁻¹ : ℝ) : ℂ) • E a := fun a => by
        rw [Prod.smul_fst, hEF, smul_smul, ← Complex.ofReal_mul, ← div_eq_inv_mul]
        rfl
      simp only [h3]
      rw [← smul_sum, hM]
    · rw [Prod.snd_sum, Prod.fst_sum]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h1 hd0.le)
      rw [hg hA, sum_div]
      exact sum_congr rfl fun a _ => by
        simp only [Prod.smul_mk, smul_eq_mul]
        ring
    · rw [Prod.snd_sum, Prod.snd_sum]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h2 hd0.le)
      rw [hg hA', sum_div]
      exact sum_congr rfl fun a _ => by
        simp only [Prod.smul_mk, smul_eq_mul]
        ring
  -- a limit point
  obtain ⟨q, ⟨hq, hq1⟩, hmin⟩ := (hK.inter_right (isClosed_singleton.preimage continuous_fst
    (t := {((d⁻¹ : ℝ) : ℂ) • (1 : Matrix (Part R D) (Part R D) ℂ)}))).exists_isMinOn
    (f := fun q => max (q.2.1 - e / d) (q.2.2 - e' / d))
    (by obtain ⟨q, h1, h2, -⟩ := key 1 one_pos; exact ⟨q, h1, h2⟩) (by fun_prop)
  have hle : max (q.2.1 - e / d) (q.2.2 - e' / d) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨p, h1, h2, h3, h4⟩ := key (δ * d) (by positivity)
    refine (hmin ⟨h1, h2⟩).trans ?_
    rw [add_div, mul_div_cancel_right₀ _ hd0.ne'] at h3 h4
    exact max_le (by linarith) (by linarith)
  obtain ⟨κ, _, w, z, hw, hw1, hz, hzq⟩ := mem_convexHull_iff_exists_fintype.mp hq
  choose E hEd hEz using hz
  have hN : ∀ a, ∃ N : Matrix (Part R D) (Part R D) ℂ, Nᴴ * N = ((d * w a : ℝ) : ℂ) • E a := fun a =>
    exists_gram (posSemidef_smul_nonneg (hEd a).1 (mul_nonneg hd0.le (hw a)))
  choose N hN using hN
  have hg : ∀ {B : Finset ι}, Disjoint B D →
      infoAfter D N ρ B C = d * ∑ a, w a * gain ρ D B C (E a) := by
    intro B hB
    rw [infoAfter_eq_sum_gain hρ N hB hC, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hN, gain_smul hρ (hEd a).1 hB hC (mul_nonneg hd0.le (hw a)), mul_assoc]
  subst hzq
  rw [Prod.snd_sum, Prod.fst_sum, Prod.snd_sum] at hle
  have e1 : ∀ a, (w a • z a).2.1 = w a * gain ρ D A C (E a) := fun a => by rw [← hEz]; rfl
  have e2 : ∀ a, (w a • z a).2.2 = w a * gain ρ D A' C (E a) := fun a => by rw [← hEz]; rfl
  have h1 : ∑ a, w a * gain ρ D A C (E a) - e / d ≤ 0 := by
    refine le_trans (le_of_eq (congrArg (· - e / d) ?_)) ((le_max_left _ _).trans hle)
    exact sum_congr rfl fun a _ => (e1 a).symm
  have h2 : ∑ a, w a * gain ρ D A' C (E a) - e' / d ≤ 0 := by
    refine le_trans (le_of_eq (congrArg (· - e' / d) ?_)) ((le_max_right _ _).trans hle)
    exact sum_congr rfl fun a _ => (e2 a).symm
  refine ⟨κ, ‹Fintype κ›, N, ?_, ?_, ?_⟩
  · have h3 : (∑ a, w a • z a).1 = ((d⁻¹ : ℝ) : ℂ) • (1 : Matrix (Part R D) (Part R D) ℂ) := hq1
    rw [Prod.fst_sum] at h3
    have h4 : ∀ a, (N a)ᴴ * N a = (d : ℂ) • (w a • z a).1 := fun a => by
      rw [hN, ← hEz, Prod.smul_fst, Complex.ofReal_mul, ← smul_smul]
      rfl
    simp only [h4]
    rw [← smul_sum, h3, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd0.ne', Complex.ofReal_one,
      one_smul]
  · rw [hg hA]
    have h3 := mul_le_mul_of_nonneg_left h1 hd0.le
    rw [mul_sub, mul_div_cancel₀ _ hd0.ne'] at h3
    linarith
  · rw [hg hA']
    have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
    rw [mul_sub, mul_div_cancel₀ _ hd0.ne'] at h3
    linarith

end Closed

/-! ### The numbers -/

section Numbers

/-- The small number that fixes the sample count for an error `ε`. -/
def rate (ε : ℝ) : ℝ := ε ^ (3 / 10000 : ℝ)

/-- The number whose tenth power is the sample count. -/
def count (y : ℝ) : ℕ := ⌊1 / y⌋₊

variable {ε y Λ : ℝ}

theorem rate_pos (h : 0 < ε) : 0 < rate ε := Real.rpow_pos_of_pos h _

theorem rate_le_one (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : rate ε ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)

theorem rate_pow (h : 0 ≤ ε) (n : ℕ) : rate ε ^ n = ε ^ (3 / 10000 * n : ℝ) := by
  rw [rate, ← Real.rpow_natCast, ← Real.rpow_mul h]

theorem rate_rpow (h : 0 ≤ ε) (c : ℝ) : rate ε ^ c = ε ^ (3 / 10000 * c) := by
  rw [rate, ← Real.rpow_mul h]

theorem third_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ε ^ (1 / 3 : ℝ) ≤ rate ε ^ 1002 := by
  rw [rate_pow h0]
  exact rpow_le_rpow_of_le_one h0 h1 (by norm_num) (by norm_num)

theorem sixth_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ε ^ (1 / 6 : ℝ) ≤ rate ε ^ 500 := by
  rw [rate_pow h0]
  exact rpow_le_rpow_of_le_one h0 h1 (by norm_num) (by norm_num)

theorem count_le (hy : 0 < y) : (count y : ℝ) ≤ 1 / y := Nat.floor_le (by positivity)

theorem lt_count (y : ℝ) : 1 / y < count y + 1 := Nat.lt_floor_add_one _

/-- The three powers of the sample count `m ^ 10` in `copy_measurement`. -/
theorem tenth_power (m : ℕ) : ((m ^ 10 : ℕ) : ℝ) ^ (1 / 10 : ℝ) = m ∧
    ((m ^ 10 : ℕ) : ℝ) ^ (-100 : ℝ) = ((m : ℝ) ^ 1000)⁻¹ ∧
    ((m ^ 10 : ℕ) : ℝ) ^ (-(1 / 6) : ℝ) = (m : ℝ) ^ (-(5 / 3) : ℝ) := by
  have h : ∀ c : ℝ, ((m ^ 10 : ℕ) : ℝ) ^ c = (m : ℝ) ^ (10 * c) := fun c => by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    norm_num
  · rw [h, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg m)]
    norm_num
  · rw [h]
    norm_num

/-- If the count is large, then `y` is small. -/
theorem mul_le_of_count (hy : 0 < y) {c : ℝ} (h : c ≤ count y) : c * y ≤ 1 := by
  have h1 := h.trans (count_le hy)
  rwa [le_div_iff₀ hy] at h1

theorem one_le_count (hy : 0 < y) (h1 : y ≤ 1) : (1 : ℝ) ≤ count y := by
  exact_mod_cast Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hy]; linarith)

theorem inv_count_le (hy : 0 < y) (h1 : y ≤ 1) : 1 / (count y : ℝ) ≤ 2 * y := by
  have h2 := one_le_count hy h1
  have h3 : 1 / y ≤ 2 * count y := by linarith [lt_count y]
  rw [div_le_iff₀ hy] at h3
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- If the count is small, then `y` is large. -/
theorem le_of_count_lt (hy : 0 < y) (hΛ : 1 ≤ Λ) (h : (count y : ℝ) < 8 * Λ) : 1 ≤ 9 * Λ * y := by
  have h1 : 1 / y < 9 * Λ := by linarith [lt_count y]
  rw [div_lt_iff₀ hy] at h1
  exact h1.le

/-- The error of Proposition 7 in terms of `ε`. -/
theorem count_rpow_le (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (count (rate ε) : ℝ) ^ (-(5 / 3) : ℝ) ≤ 4 * ε ^ (1 / 2000 : ℝ) := by
  have hy := rate_pos h0
  have hy1 := rate_le_one h0.le h1
  have hm := one_le_count hy hy1
  have h2 := inv_count_le hy hy1
  rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), ← one_div]
  calc (1 / (count (rate ε) : ℝ)) ^ (5 / 3 : ℝ) ≤ (2 * rate ε) ^ (5 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    _ = 2 ^ (5 / 3 : ℝ) * ε ^ (1 / 2000 : ℝ) := by
        rw [Real.mul_rpow zero_le_two hy.le, rate_rpow h0.le]
        norm_num
    _ ≤ 2 ^ (2 : ℝ) * ε ^ (1 / 2000 : ℝ) := by
        gcongr
        · norm_num
        · norm_num
    _ = _ := by norm_num

/-- For large errors the bound of `shielded_of_bufferInfo` is trivial. -/
theorem trivial_le (h0 : 0 < ε) (hΛ : 1 ≤ Λ) (h : 1 < ε ∨ (count (rate ε) : ℝ) < 8 * Λ) :
    2 * Λ ≤ 100 * Λ ^ 3 * ε ^ (1 / 2000 : ℝ) := by
  have h3 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  rcases h with h | h
  · have h1 : 1 ≤ ε ^ (1 / 2000 : ℝ) := Real.one_le_rpow h.le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 100 * Λ ^ 3)]
  · have hy := rate_pos h0
    have h1 := Real.one_le_rpow (le_of_count_lt hy hΛ h) (show (0 : ℝ) ≤ 5 / 3 by norm_num)
    rw [Real.mul_rpow (by positivity) hy.le, Real.mul_rpow (by norm_num) (by linarith),
      rate_rpow h0.le] at h1
    have h2 : (9 : ℝ) ^ (5 / 3 : ℝ) ≤ 50 := by
      have h4 : (9 : ℝ) ^ (5 / 3 : ℝ) = (9 ^ 5) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have h5 : (50 : ℝ) = (50 ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h4, h5]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h4 : Λ ^ (5 / 3 : ℝ) ≤ Λ ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)
    have h5 : (3 / 10000 * (5 / 3) : ℝ) = 1 / 2000 := by norm_num
    rw [h5] at h1
    have h6 : 0 ≤ ε ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h0.le _
    calc 2 * Λ ≤ 2 * Λ * (9 ^ (5 / 3 : ℝ) * Λ ^ (5 / 3 : ℝ) * ε ^ (1 / 2000 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ ≤ 2 * Λ * (50 * Λ ^ 2 * ε ^ (1 / 2000 : ℝ)) := by gcongr
      _ = _ := by ring

/-- The vector error is small enough for the sample count of the error `ε`. -/
theorem vector_error_le (h0 : 0 < ε) (h1 : ε ≤ 1) (hΛ : 1 ≤ Λ) (h : 8 * Λ ≤ count (rate ε)) :
    44 * Λ ^ 2 * ε ^ (1 / 3 : ℝ) ≤ ((count (rate ε) : ℝ) ^ 1000)⁻¹ := by
  have hy := rate_pos h0
  set y := rate ε with hyd
  have h2 := mul_le_of_count hy h
  have h3 : y * count y ≤ 1 := by rw [mul_comm]; exact mul_le_of_count hy le_rfl
  have hm : (0 : ℝ) < count y := by linarith
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h4 : (Λ * y) ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc 44 * Λ ^ 2 * ε ^ (1 / 3 : ℝ) * (count y : ℝ) ^ 1000
      ≤ 44 * Λ ^ 2 * y ^ 1002 * (count y : ℝ) ^ 1000 := by
        gcongr
        exact third_le h0.le h1
    _ = 44 * (Λ * y) ^ 2 * (y * count y) ^ 1000 := by ring
    _ ≤ 44 * (1 / 8) ^ 2 * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) h3
    _ ≤ 1 := by norm_num

end Numbers

/-! ### One scale -/

section OneScale
variable {W : Type} [Fintype W] [DecidableEq W] {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {σ : Matrix (Joint S) (Joint S) ℂ} {Q E X X' : Finset W} {Λ ε : ℝ}

theorem disjoint_orig_copy (X Q : Finset W) : Disjoint (orig X) (copy Q) := by
  rw [disjoint_left]
  intro p h1 h2
  rw [mem_orig] at h1
  rw [mem_copy, h1.2] at h2
  exact Bool.noConfusion h2.2

theorem disjoint_both_copy (h : Disjoint Q E) : Disjoint (both E) (copy Q) := by
  rw [disjoint_left]
  intro p h1 h2
  exact disjoint_left.mp h (mem_copy.mp h2).1 (mem_both.mp h1)

theorem sum_log_orig (X : Finset W) : ∑ p ∈ orig X, Real.log (Fintype.card (Doubled S p)) =
    ∑ x ∈ X, Real.log (Fintype.card (S x)) := by
  rw [orig, sum_map]
  rfl

/-- Registers with one letter do not matter for the mean information. -/
theorem infoAfter_core {κ : Type} [Fintype κ] (hσ : IsDensity σ) {D : Finset (W × Bool)}
    (M : κ → Matrix (Part (Doubled S) D) (Part (Doubled S) D) ℂ) (X : Finset W) (C : Finset (W × Bool)) :
    infoAfter D M (canonical σ) (orig X) C = infoAfter D M (canonical σ) (orig (core S X)) C :=
  infoAfter_congr_trivial (isDensity_canonical hσ) M (fun p hp => by
    rw [mem_orig, mem_orig, mem_core_iff (S := S) (x := p.1) hp]) C

/-- The bounds can be attained if they hold up to every positive number. -/
theorem _root_.GibbsDepth.Reg.Shielded₂.of_forall (hσ : IsDensity σ) (hd : Disjoint Q E) {e e' : ℝ}
    (h : ∀ δ > 0, Shielded₂ σ Q E X X' (e + δ) (e' + δ)) : Shielded₂ σ Q E X X' e e' :=
  exists_measurement_of_forall (isDensity_canonical hσ) (disjoint_orig_copy X Q) (disjoint_orig_copy X' Q)
    (disjoint_both_copy hd) h

theorem infoAfter_orig_le {κ : Type} [Fintype κ] (hσ : IsDensity σ)
    {M : κ → Matrix (Part (Doubled S) (copy Q)) (Part (Doubled S) (copy Q)) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (X E : Finset W) :
    infoAfter (copy Q) M (canonical σ) (orig X) (both E) ≤ 2 * ∑ x ∈ X, Real.log (Fintype.card (S x)) := by
  have h := @infoAfter_le (W × Bool) κ _ _ (Doubled S) _ _ _ (copy Q) (canonical σ) M (isDensity_canonical hσ)
  have h1 := h hM (orig X) (both E)
  rwa [sum_log_orig] at h1

theorem infoAfter_orig_union_le {κ : Type} [Fintype κ] (hσ : IsDensity σ)
    {M : κ → Matrix (Part (Doubled S) (copy Q)) (Part (Doubled S) (copy Q)) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (X Y E : Finset W) :
    infoAfter (copy Q) M (canonical σ) (orig (X ∪ Y)) (both E) ≤
      infoAfter (copy Q) M (canonical σ) (orig X) (both E) +
        2 * ∑ x ∈ Y, Real.log (Fintype.card (S x)) := by
  have h := @infoAfter_union_le (W × Bool) κ _ _ (Doubled S) _ _ _ (copy Q) (canonical σ) M
    (isDensity_canonical hσ)
  have h1 := h hM (orig X) (orig Y) (both E)
  rwa [sum_log_orig, orig, orig, ← map_union] at h1

/-- Without any measurement the information is at most twice the log dimension. -/
theorem shielded₂_trivial (hσ : IsDensity σ) (Q E X X' : Finset W) :
    Shielded₂ σ Q E X X' (2 * ∑ x ∈ X, Real.log (Fintype.card (S x)))
      (2 * ∑ x ∈ X', Real.log (Fintype.card (S x))) := by
  obtain ⟨M, hM⟩ : ∃ M : Unit → Matrix (Part (Doubled S) (copy Q)) (Part (Doubled S) (copy Q)) ℂ,
      ∑ a, (M a)ᴴ * M a = 1 := ⟨fun _ => 1, by
    rw [Fintype.sum_unique]
    simp only [conjTranspose_one, Matrix.one_mul]⟩
  exact ⟨Unit, inferInstance, M, hM, infoAfter_orig_le hσ hM X E, infoAfter_orig_le hσ hM X' E⟩

/-- `shielded_of_bufferInfo` for a positive error. -/
theorem shielded_of_pos (hσ : IsDensity σ) (hX : X ⊆ Q) (hΛ : 1 ≤ Λ)
    (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ) (h0 : 0 < ε) (hε : bufferInfo σ X Q ≤ ε) :
    Shielded σ Q Qᶜ X (100 * Λ ^ 3 * ε ^ (1 / 2000 : ℝ)) := by
  have hXL : ∑ x ∈ X, Real.log (Fintype.card (S x)) ≤ Λ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun x _ _ => log_card_nonneg x).trans hL
  by_cases hc : 1 < ε ∨ (count (rate ε) : ℝ) < 8 * Λ
  · obtain ⟨κ, _, M, hM, h1, -⟩ := shielded₂_trivial hσ Q Qᶜ X X
    exact ⟨κ, _, M, hM, h1.trans ((by linarith : _ ≤ 2 * Λ).trans (trivial_le h0 hΛ hc))⟩
  · rw [not_or, not_lt, not_lt] at hc
    obtain ⟨h1, h2⟩ := hc
    set m := count (rate ε) with hm
    have hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ := fun x =>
      (single_le_sum (fun y _ => log_card_nonneg y) (mem_univ x)).trans hL
    obtain ⟨V, hV, he⟩ := exists_isometry_two (Nr := univ) hσ hX (Λ := Λ) (Λ₀ := Λ) (ε' := 0) hΛ hD hL hL hε
      (by rw [sdiff_eq_empty_iff_subset.mpr (subset_univ X), bufferInfo, cmi_empty_left])
    rw [Real.zero_rpow (by norm_num), mul_zero, add_zero] at he
    obtain ⟨hf, hf', hf''⟩ := tenth_power m
    obtain ⟨n, M, hM, -, h3⟩ := copy_measurement hσ ((core_subset X).trans hX) (f := m ^ 10)
      (by rw [hf]; linarith) hV (by
        rw [hf']
        exact he.trans (vector_error_le h0 h1 hΛ h2))
    refine ⟨Fin n, inferInstance, M, hM, ?_⟩
    rw [infoAfter_core hσ]
    refine h3.trans ?_
    rw [hf'']
    have h4 := count_rpow_le h0 h1
    have h5 : 0 ≤ ε ^ (1 / 2000 : ℝ) := Real.rpow_nonneg h0.le _
    have h6 : 0 ≤ ∑ x, Real.log (Fintype.card (S x)) := sum_log_card_nonneg univ
    have h7 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
    calc 6 * (1 + ∑ x, Real.log (Fintype.card (S x))) * (m : ℝ) ^ (-(5 / 3) : ℝ)
        ≤ 6 * (Λ + Λ) * (4 * ε ^ (1 / 2000 : ℝ)) := by gcongr
      _ = 48 * Λ * ε ^ (1 / 2000 : ℝ) := by ring
      _ ≤ 100 * Λ ^ 3 * ε ^ (1 / 2000 : ℝ) := by gcongr; norm_num

/-- **One scale: a Markov bound gives a measurement that shields.** Let `X ⊆ Q`, and let the information
between `X` and the complement of `Q`, given the sites in between, be at most `ε`. Then some measurement of
the copies of `Q` leaves at most the information `100 Λ³ ε^{1/2000}` between `X` and the complement of `Q`
with its copies. This is Proposition 7 in the form (207), with the vector error from Eq. (153). -/
theorem _root_.GibbsDepth.Reg.shielded_of_bufferInfo (hσ : IsDensity σ) (hX : X ⊆ Q) (hΛ : 1 ≤ Λ)
    (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ) (hε : bufferInfo σ X Q ≤ ε) :
    Shielded σ Q Qᶜ X (100 * Λ ^ 3 * ε ^ (1 / 2000 : ℝ)) := by
  have h0 : 0 ≤ ε := (bufferInfo_nonneg hσ hX).trans hε
  have hd : Disjoint X Qᶜ := disjoint_compl_right.mono_left hX
  rcases h0.eq_or_lt with rfl | h0
  · refine (Shielded₂.of_forall (X' := X) (e' := 100 * Λ ^ 3 * 0 ^ (1 / 2000 : ℝ)) hσ disjoint_compl_right
      fun δ hδ => ?_).one
    rw [Real.zero_rpow (by norm_num), mul_zero, zero_add]
    have h1 : 0 < δ / (100 * Λ ^ 3) := by positivity
    have h2 := shielded_of_pos hσ hX hΛ hL (Real.rpow_pos_of_pos h1 2000)
      (hε.trans (Real.rpow_nonneg h1.le _))
    rw [← Real.rpow_mul h1.le, show (2000 * (1 / 2000) : ℝ) = 1 by norm_num, Real.rpow_one,
      mul_div_cancel₀ _ (by positivity)] at h2
    exact h2.two hσ hd Subset.rfl
  · exact shielded_of_pos hσ hX hΛ hL h0 hε

end OneScale

/-! ### The numbers for two scales -/

section Numbers
variable {ε ε' Λ Λ₀ L l : ℝ}

theorem one_add_log_le (hΛ : 1 ≤ Λ) : 1 + Real.log Λ ≤ Λ := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < Λ by linarith)]

/-- The error of Section 10.5 for the sample count `p = ⌊1/u⌋` and the paired information `v = u⁸`. -/
theorem exteriorError_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 8) (h1 : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ) (hl : l ≤ Λ₀)
    (hL0 : 0 ≤ L) (hL : L ≤ Λ) :
    exteriorError (count u) l L (u ^ 8) ≤ 4 * √(Λ₀ * (1 + Real.log Λ) * u) := by
  have hΛ : 1 ≤ Λ := h1.trans h01
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have hp := inv_count_le hu (by linarith)
  have hp1 := one_le_count hu (by linarith)
  have hp0 : (0 : ℝ) < count u := by linarith
  set s := √(Λ₀ * (1 + Real.log Λ) * u) with hs
  have hK : 1 ≤ Λ₀ * (1 + Real.log Λ) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hs0 : u ≤ Λ₀ * (1 + Real.log Λ) * u := le_mul_of_one_le_left hu.le hK
  -- the first term
  have t1 : √((1 + l) / count u) ≤ 2 * s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hs, Real.sq_sqrt (by positivity)]
    calc (1 + l) / count u = (1 + l) * (1 / count u) := by ring
      _ ≤ (Λ₀ + Λ₀) * (1 / count u) := by gcongr
      _ ≤ (Λ₀ + Λ₀) * (2 * u) := by gcongr
      _ = 2 ^ 2 * (Λ₀ * 1 * u) := by ring
      _ ≤ 2 ^ 2 * (Λ₀ * (1 + Real.log Λ) * u) := by gcongr; linarith
  -- the second term
  have t2 : (count u : ℝ) ^ (-90 : ℝ) ≤ s := by
    refine le_trans ?_ (Real.le_sqrt_of_sq_le (?_ : (2 * u) ^ 2 ≤ Λ₀ * (1 + Real.log Λ) * u))
    · calc (count u : ℝ) ^ (-90 : ℝ) ≤ (count u : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
        _ = 1 / count u := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 2 * u := hp
    · calc (2 * u) ^ 2 = 4 * u * u := by ring
        _ ≤ 1 * u := by gcongr; linarith
        _ ≤ _ := by rwa [one_mul]
  -- the third term
  have t3 : (u ^ 8) ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / u ^ 8)) ≤ s := by
    have e1 : (u ^ 8) ^ (1 / 4 : ℝ) = u ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_natCast]
      norm_num
    have h2 : Real.log ((1 + L) / u ^ 8) ≤ 1 + Real.log Λ + 8 * (1 / u - 1) := by
      rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
      have h3 : Real.log (1 + L) ≤ 1 + Real.log Λ := by
        have h4 : Real.log (1 + L) ≤ Real.log (2 * Λ) := Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul two_ne_zero (by linarith)] at h4
        linarith [Real.log_two_lt_d9]
      have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity)
      rw [one_div, Real.log_inv] at h5
      rw [one_div]
      push_cast
      linarith
    have hu2 : 1 ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
    rw [e1, ← Real.sqrt_sq (show 0 ≤ u ^ 2 by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc (u ^ 2) ^ 2 * (1 + Real.log ((1 + L) / u ^ 8))
        ≤ (u ^ 2) ^ 2 * (9 * (1 + Real.log Λ) * (1 / u)) := by
          have q1 : 1 + Real.log Λ ≤ (1 + Real.log Λ) * (1 / u) := le_mul_of_one_le_right (by linarith) hu2
          have q2 : 1 / u ≤ (1 + Real.log Λ) * (1 / u) := le_mul_of_one_le_left (by linarith) (by linarith)
          gcongr
          linarith
      _ = 9 * u ^ 2 * (1 * (1 + Real.log Λ) * u) := by field_simp
      _ ≤ 9 * (1 / 8) ^ 2 * (Λ₀ * (1 + Real.log Λ) * u) := by gcongr
      _ ≤ 1 * (Λ₀ * (1 + Real.log Λ) * u) := by
          gcongr
          norm_num
      _ = _ := one_mul _
  rw [exteriorError]
  linarith

/-- The two vector errors and the paired information for the sample counts of the errors `ε` and `ε'`. -/
theorem two_scale_facts (h0 : 0 < ε) (h1 : ε ≤ 1) (h0' : 0 < ε') (h1' : ε' ≤ 1) (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (hc : 8 * Λ₀ ≤ count (rate ε)) (hc' : 8 * Λ ≤ count (rate ε')) :
    max (rate ε) (rate ε') ≤ 1 / 8 ∧ 44 * Λ₀ ^ 2 * ε ^ (1 / 3 : ℝ) + 44 * Λ₀ * Λ * ε' ^ (1 / 3 : ℝ) ≤
        ((count (max (rate ε) (rate ε')) : ℝ) ^ 100)⁻¹ ∧
      112 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ) ≤ max (rate ε) (rate ε') ^ 8 := by
  have hx := rate_pos h0
  have hy := rate_pos h0'
  have e1 := third_le h0.le h1
  have e2 := third_le h0'.le h1'
  have e3 := sixth_le h0.le h1
  have e4 := sixth_le h0'.le h1'
  have k1 := mul_le_of_count hx hc
  have k2 := mul_le_of_count hy hc'
  set x := rate ε
  set y := rate ε'
  set u := max x y with hu
  have hxu : x ≤ u := le_max_left _ _
  have hyu : y ≤ u := le_max_right _ _
  have hu0 : 0 < u := hx.trans_le hxu
  have hΛ : 1 ≤ Λ := hΛ₀.trans h01
  have a1 : Λ₀ * x ≤ 1 / 8 := by linarith
  have a2 : Λ * y ≤ 1 / 8 := by linarith
  have hu1 : u ≤ 1 / 8 := max_le ((le_mul_of_one_le_left hx.le hΛ₀).trans a1)
    ((le_mul_of_one_le_left hy.le hΛ).trans a2)
  have a3 : Λ₀ * y ≤ 1 / 8 := (mul_le_mul_of_nonneg_right h01 hy.le).trans a2
  have a4 : 0 ≤ Λ₀ * x := by positivity
  have a5 : 0 ≤ Λ * y := by positivity
  have a6 : 0 ≤ Λ₀ * y := by positivity
  refine ⟨hu1, ?_, ?_⟩
  · have h3 : u * count u ≤ 1 := by rw [mul_comm]; exact mul_le_of_count hu0 le_rfl
    have hm := one_le_count hu0 (by linarith)
    rw [← one_div, le_div_iff₀ (by positivity)]
    have b1 : 44 * Λ₀ ^ 2 * ε ^ (1 / 3 : ℝ) + 44 * Λ₀ * Λ * ε' ^ (1 / 3 : ℝ) ≤ u ^ 100 := by
      calc 44 * Λ₀ ^ 2 * ε ^ (1 / 3 : ℝ) + 44 * Λ₀ * Λ * ε' ^ (1 / 3 : ℝ)
          ≤ 44 * Λ₀ ^ 2 * x ^ 1002 + 44 * Λ₀ * Λ * y ^ 1002 := by gcongr
        _ = 44 * (Λ₀ * x) ^ 2 * x ^ 1000 + 44 * ((Λ₀ * y) * (Λ * y)) * y ^ 1000 := by ring
        _ ≤ 44 * (1 / 8) ^ 2 * u ^ 1000 + 44 * (1 / 8 * (1 / 8)) * u ^ 1000 := by gcongr
        _ = 11 / 8 * u ^ 900 * u ^ 100 := by ring
        _ ≤ 11 / 8 * u * u ^ 100 := by
            gcongr
            exact pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        _ ≤ 1 * u ^ 100 := by gcongr; linarith
        _ = u ^ 100 := one_mul _
    calc _ ≤ u ^ 100 * (count u : ℝ) ^ 100 := by gcongr
      _ = (u * count u) ^ 100 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) h3
  · calc 112 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ)
        ≤ 112 * Λ₀ ^ 3 * x ^ 500 + 224 * Λ ^ 3 * y ^ 500 := by gcongr
      _ = 112 * (Λ₀ * x) ^ 3 * x ^ 497 + 224 * (Λ * y) ^ 3 * y ^ 497 := by ring
      _ ≤ 112 * (1 / 8) ^ 3 * u ^ 497 + 224 * (1 / 8) ^ 3 * u ^ 497 := by gcongr
      _ = 21 / 32 * u ^ 489 * u ^ 8 := by ring
      _ ≤ 21 / 32 * 1 * u ^ 8 := by
          gcongr
          exact pow_le_one₀ hu0.le (by linarith)
      _ ≤ u ^ 8 := by linarith [pow_nonneg hu0.le 8]

/-- The bound for the protected region with near sites. -/
theorem near_error_le (h0 : 0 < ε) (h1 : ε ≤ 1) (h0' : 0 < ε') (h1' : ε' ≤ 1) (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (hl : l ≤ Λ₀) (hL0 : 0 ≤ L) (hL : L ≤ Λ) {q : ℝ} (hq : q ≤ 4 * ε' ^ (1 / 2000 : ℝ))
    {δ : ℝ} (hδ : δ ≤ 4 * √(Λ₀ * (1 + Real.log Λ) * max (rate ε) (rate ε'))) :
    202 * (1 + l) * √δ + 11 * (1 + L) * q ≤
      1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) := by
  have hx := rate_pos h0
  have hy := rate_pos h0'
  have hΛ : 1 ≤ Λ := hΛ₀.trans h01
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  set K := Λ₀ * (1 + Real.log Λ) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hΛ₀ (by linarith)
  set u := max (rate ε) (rate ε') with hu
  have hu0 : 0 < u := hx.trans_le (le_max_left _ _)
  -- the fourth root
  have k1 : √δ ≤ 2 * (K * u) ^ (1 / 4 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hδ.trans (le_of_eq ?_)⟩
    rw [mul_pow, ← Real.rpow_natCast ((K * u) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity),
      Real.sqrt_eq_rpow]
    norm_num
  have k2 : (K * u) ^ (1 / 4 : ℝ) ≤ K * ε ^ (1 / 14000 : ℝ) + K * ε' ^ (1 / 14000 : ℝ) := by
    have c1 : ∀ {t : ℝ}, 0 < t → t ≤ 1 → (K * rate t) ^ (1 / 4 : ℝ) ≤ K * t ^ (1 / 14000 : ℝ) := by
      intro t ht ht1
      rw [Real.mul_rpow (by linarith) (rate_pos ht).le, rate_rpow ht.le]
      have c2 : K ^ (1 / 4 : ℝ) ≤ K := by
        simpa using Real.rpow_le_rpow_of_exponent_le hK1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      have c3 : t ^ (3 / 10000 * (1 / 4) : ℝ) ≤ t ^ (1 / 14000 : ℝ) :=
        rpow_le_rpow_of_le_one ht.le ht1 (by norm_num) (by norm_num)
      gcongr
    have p1 : 0 ≤ K * ε ^ (1 / 14000 : ℝ) := by positivity
    have p2 : 0 ≤ K * ε' ^ (1 / 14000 : ℝ) := by positivity
    rcases le_total (rate ε) (rate ε') with h | h
    · rw [hu, max_eq_right h]
      linarith [c1 h0' h1']
    · rw [hu, max_eq_left h]
      linarith [c1 h0 h1]
  have k3 : ε' ^ (1 / 2000 : ℝ) ≤ ε' ^ (1 / 14000 : ℝ) :=
    rpow_le_rpow_of_le_one h0'.le h1' (by norm_num) (by norm_num)
  have k4 : Λ₀ * K ≤ Λ ^ 3 := by
    have := one_add_log_le hΛ
    calc Λ₀ * K = Λ₀ * Λ₀ * (1 + Real.log Λ) := by rw [hK]; ring
      _ ≤ Λ * Λ * Λ := by gcongr
      _ = Λ ^ 3 := by ring
  have k5 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have p2 : 0 ≤ ε' ^ (1 / 14000 : ℝ) := by positivity
  have p1 : 0 ≤ ε ^ (1 / 14000 : ℝ) := by positivity
  calc 202 * (1 + l) * √δ + 11 * (1 + L) * q
      ≤ 202 * (Λ₀ + Λ₀) * (2 * (K * ε ^ (1 / 14000 : ℝ) + K * ε' ^ (1 / 14000 : ℝ))) +
        11 * (Λ + Λ) * (4 * ε' ^ (1 / 14000 : ℝ)) := by
        have h2 : √δ ≤ 2 * (K * ε ^ (1 / 14000 : ℝ) + K * ε' ^ (1 / 14000 : ℝ)) :=
          k1.trans (by linarith)
        have h3 : q ≤ 4 * ε' ^ (1 / 14000 : ℝ) := hq.trans (by linarith)
        have h4 : 11 * (1 + L) * q ≤ 11 * (1 + L) * (4 * ε' ^ (1 / 14000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        refine add_le_add ?_ (h4.trans ?_) <;> gcongr
    _ = 808 * (Λ₀ * K) * ε ^ (1 / 14000 : ℝ) + 808 * (Λ₀ * K) * ε' ^ (1 / 14000 : ℝ) +
        88 * Λ * ε' ^ (1 / 14000 : ℝ) := by ring
    _ ≤ 1000 * (Λ₀ * K) * ε ^ (1 / 14000 : ℝ) + 808 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) +
        192 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) := by
        gcongr
        · norm_num
        · norm_num
    _ = _ := by rw [hK]; ring

/-- For large errors the near sites may be treated with the trivial bound. -/
theorem trivial_near_le (h0 : 0 < ε) (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (h : 1 < ε ∨ (count (rate ε) : ℝ) < 8 * Λ₀) :
    2 * Λ₀ ≤ 1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) := by
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg (hΛ₀.trans h01)
  have h3 : ∀ {t : ℝ}, 1 ≤ t → 1 ≤ 9 * Λ₀ * t := fun ht =>
    one_le_mul_of_one_le_of_one_le (by linarith) ht
  suffices h2 : 1 ≤ 9 * Λ₀ * ε ^ (1 / 14000 : ℝ) by
    have h4 : 0 ≤ ε ^ (1 / 14000 : ℝ) := Real.rpow_nonneg h0.le _
    calc 2 * Λ₀ ≤ 2 * Λ₀ * (9 * Λ₀ * ε ^ (1 / 14000 : ℝ)) := le_mul_of_one_le_right (by linarith) h2
      _ = 18 * Λ₀ ^ 2 * 1 * ε ^ (1 / 14000 : ℝ) := by ring
      _ ≤ 1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) := by gcongr <;> linarith
  rcases h with h | h
  · exact h3 (Real.one_le_rpow h.le (by norm_num))
  · rcases le_or_gt ε 1 with h1 | h1
    · refine (le_of_count_lt (rate_pos h0) hΛ₀ h).trans ?_
      gcongr
      exact rpow_le_rpow_of_le_one h0.le h1 (by norm_num) (by norm_num)
    · exact h3 (Real.one_le_rpow h1.le (by norm_num))

end Numbers

/-! ### Two scales -/

section TwoScales
variable {W : Type} [Fintype W] [DecidableEq W] {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {σ : Matrix (Joint S) (Joint S) ℂ} {N : ℕ → Finset W} {Q E X X' Nr D₀ : Finset W} {Λ Λ₀ ε ε' : ℝ}

/-- The paired information of a belt, for parts of the two ends. -/
theorem belt_le (hσ : IsDensity σ) {M M' : Finset W} (hM : M ⊆ M') (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀) (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ)
    (hL₀ : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀) (hε : bufferInfo σ M M' ≤ ε)
    (hε' : bufferInfo σ (M \ Nr) M' ≤ ε') {A C : Finset (W × Bool)} (hA : A ⊆ both M) (hC : C ⊆ both M'ᶜ) :
    cmi (canonical σ) A C (orig (M' \ M)) ≤
      112 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ) := by
  have hd : Disjoint (both M) (both M'ᶜ) := by
    rw [disjoint_left]
    intro p h1 h2
    exact mem_compl.mp (mem_both.mp h2) (hM (mem_both.mp h1))
  exact (cmi_mono (isDensity_canonical hσ) hd hA hC _).trans
    (cmi_canonical_buffer_le' hσ hM hΛ₀ h01 hD hL hL₀ hε hε')

/-- `shielded₂_of_bufferInfo` for positive errors, with the near sites in the place of `D₀`. -/
theorem shielded₂_of_pos (hσ : IsDensity σ) (hN : ∀ j < 4, N j ⊆ N (j + 1)) (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀) (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ)
    (hL₀ : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀) (h0 : 0 < ε) (h0' : 0 < ε')
    (hε : ∀ j < 4, bufferInfo σ (N j) (N (j + 1)) ≤ ε)
    (hε' : ∀ j < 4, bufferInfo σ (N j \ Nr) (N (j + 1)) ≤ ε') :
    Shielded₂ σ (N 4) (N 4)ᶜ (N 0) (N 0 \ Nr)
      (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ))
      (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)) := by
  have hΛ : 1 ≤ Λ := hΛ₀.trans h01
  have hN0 : N 0 ⊆ N 1 := hN 0 (by norm_num)
  have hN1 : N 1 ⊆ N 2 := hN 1 (by norm_num)
  have hN2 : N 2 ⊆ N 3 := hN 2 (by norm_num)
  have hN3 : N 3 ⊆ N 4 := hN 3 (by norm_num)
  have hN14 : N 1 ⊆ N 4 := hN1.trans (hN2.trans hN3)
  have hd0 : Disjoint (N 0) (N 4)ᶜ := disjoint_compl_right.mono_left (hN0.trans hN14)
  have hd0' : Disjoint (N 0 \ Nr) (N 4)ᶜ := hd0.mono_left sdiff_subset
  have hsum : ∀ X : Finset W, ∑ x ∈ X, Real.log (Fintype.card (S x)) ≤ Λ := fun X =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun x _ _ => log_card_nonneg x).trans hL
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have q1 : 0 ≤ 1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) := by positivity
  have q2 : 0 ≤ ε' ^ (1 / 14000 : ℝ) := by positivity
  have q3 : 0 ≤ ε' ^ (1 / 2000 : ℝ) := by positivity
  by_cases hc' : 1 < ε' ∨ (count (rate ε') : ℝ) < 8 * Λ
  · -- no measurement
    have h1 := trivial_le h0' hΛ hc'
    have h2 : 2 * Λ ≤ 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) := by
      have h3 := trivial_near_le (Λ := Λ) h0' hΛ le_rfl hc'
      refine h3.trans ?_
      have h4 := one_add_log_le hΛ
      calc 1000 * Λ ^ 2 * (1 + Real.log Λ) * ε' ^ (1 / 14000 : ℝ)
          ≤ 1000 * Λ ^ 2 * Λ * ε' ^ (1 / 14000 : ℝ) := by gcongr
        _ = _ := by ring
    obtain ⟨κ, _, M, hM, k1, k2⟩ := shielded₂_trivial hσ (N 4) (N 4)ᶜ (N 0) (N 0 \ Nr)
    exact ⟨κ, _, M, hM, k1.trans (by linarith [hsum (N 0)]), k2.trans (by linarith [hsum (N 0 \ Nr)])⟩
  rw [not_or, not_lt, not_lt] at hc'
  obtain ⟨h1', hc'⟩ := hc'
  by_cases hc : 1 < ε ∨ (count (rate ε) : ℝ) < 8 * Λ₀
  · -- one scale for the far sites, and the trivial bound for the near sites
    have h1 := trivial_near_le h0 hΛ₀ h01 hc
    have hX : N 0 \ Nr ⊆ N 1 := sdiff_subset.trans hN0
    obtain ⟨κ, _, M, hM, k1⟩ := shielded_of_pos hσ hX hΛ hL h0' (hε' 0 (by norm_num))
    have k2 : Shielded₂ σ (N 1) (N 1)ᶜ (N 0 \ Nr ∪ N 0 ∩ Nr) (N 0 \ Nr)
        (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ) + 2 * ∑ x ∈ N 0 ∩ Nr, Real.log (Fintype.card (S x)))
        (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)) :=
      ⟨κ, _, M, hM, (infoAfter_orig_union_le hσ hM _ _ _).trans (add_le_add_left k1 _), k1⟩
    have hd1 : Disjoint (N 0 \ Nr ∪ N 0 ∩ Nr) (N 1)ᶜ :=
      disjoint_compl_right.mono_left (union_subset hX (inter_subset_left.trans hN0))
    obtain ⟨κ, _, M, hM, k3, k4⟩ := k2.mono (Y := N 0) (Y' := N 0 \ Nr) hσ hN14
      (compl_subset_compl.mpr hN14) hd1 (disjoint_compl_right.mono_left hX)
      (fun x hx => by
        rw [mem_union, mem_sdiff, mem_inter]
        tauto) Subset.rfl
    refine ⟨κ, _, M, hM, k3.trans ?_, k4⟩
    have h2 : ∑ x ∈ N 0 ∩ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀ :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => log_card_nonneg x).trans hL₀
    have h3 : ε' ^ (1 / 2000 : ℝ) ≤ ε' ^ (1 / 14000 : ℝ) :=
      rpow_le_rpow_of_le_one h0'.le h1' (by norm_num) (by norm_num)
    have h4 : 100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ) ≤ 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) := by
      gcongr
      norm_num
    linarith
  rw [not_or, not_lt, not_lt] at hc
  obtain ⟨h1, hc⟩ := hc
  -- the sample counts
  obtain ⟨u1, he₁, hv⟩ := two_scale_facts h0 h1 h0' h1' hΛ₀ h01 hc hc'
  have hu0 : 0 < max (rate ε) (rate ε') := (rate_pos h0).trans_le (le_max_left _ _)
  have hpm : count (max (rate ε) (rate ε')) ≤ count (rate ε') :=
    Nat.floor_le_floor (one_div_le_one_div_of_le (rate_pos h0') (le_max_right _ _))
  have hp2 : 2 ≤ count (max (rate ε) (rate ε')) := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hu0]
    push_cast
    linarith
  have hδ := fun {l L : ℝ} => exteriorError_le (Λ := Λ) (l := l) (L := L) hu0 u1 hΛ₀ h01
  have hnear := fun {l L q : ℝ} => near_error_le (l := l) (L := L) (q := q) h0 h1 h0' h1' hΛ₀ h01
  set u := max (rate ε) (rate ε')
  set p := count u
  have hq := count_rpow_le h0' h1'
  have he₂ := vector_error_le h0' h1' hΛ hc'
  set m := count (rate ε')
  obtain ⟨hf, hf', hf''⟩ := tenth_power m
  have hp' : (p : ℝ) ^ (-100 : ℝ) = ((p : ℝ) ^ 100)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg p)]
    norm_num
  -- the two isometries
  have hX : N 0 \ Nr ⊆ N 1 := sdiff_subset.trans hN0
  obtain ⟨V₁, hV₁, e₁⟩ := exists_isometry_two (Nr := Nr) hσ hN0 hΛ₀ hD hL hL₀ (hε 0 (by norm_num))
    (hε' 0 (by norm_num))
  obtain ⟨V₂, hV₂, e₂⟩ := exists_isometry_two (Nr := univ) (Λ₀ := Λ) (ε' := 0) hσ hX hΛ
    (fun x => (hD x).trans h01) hL hL (hε' 0 (by norm_num))
    (by rw [sdiff_eq_empty_iff_subset.mpr (subset_univ _), bufferInfo, cmi_empty_left])
  rw [Real.zero_rpow (by norm_num), mul_zero, add_zero] at e₂
  -- the belts
  have hsub : ∀ {X Y : Finset W}, X ⊆ Y → orig X ⊆ both Y := fun h p hp =>
    mem_both.mpr (h (mem_orig.mp hp).1)
  have hsub' : ∀ {X Y : Finset W}, X ⊆ Y → copy X ⊆ both Y := fun h p hp =>
    mem_both.mpr (h (mem_copy.mp hp).1)
  have hcR : core S (N 0) ⊆ N 0 := core_subset _
  have b1 := belt_le (A := orig (core S (N 0)) ∪ copy (N 1))
    (C := orig (N 3 \ N 2 ∪ N 4 \ N 3 ∪ (N 4)ᶜ)) hσ hN1 hΛ₀ h01 hD hL hL₀
    (hε 1 (by norm_num)) (hε' 1 (by norm_num)) (union_subset (hsub (hcR.trans hN0)) (hsub' Subset.rfl))
    (hsub fun x hx => by
      have a1 := @hN2 x
      have a2 := @hN3 x
      simp only [mem_union, mem_sdiff, mem_compl] at hx ⊢
      tauto)
  have b2 := belt_le (A := orig (N 2 \ N 1)) (C := orig (N 4 \ N 3 ∪ (N 4)ᶜ)) hσ hN2 hΛ₀ h01 hD hL hL₀
    (hε 2 (by norm_num)) (hε' 2 (by norm_num)) (hsub sdiff_subset)
    (hsub fun x hx => by
      have a2 := @hN3 x
      simp only [mem_union, mem_sdiff, mem_compl] at hx ⊢
      tauto)
  have b3 := belt_le (A := orig (core S (N 0)) ∪ copy (N 1)) (C := both (N 4)ᶜ) hσ hN3 hΛ₀ h01 hD hL hL₀
    (hε 3 (by norm_num)) (hε' 3 (by norm_num))
    (union_subset (hsub (hcR.trans (hN0.trans (hN1.trans hN2)))) (hsub' (hN1.trans hN2))) Subset.rfl
  have hu8 : u ^ 8 ≤ 1 / 4 := by
    calc u ^ 8 ≤ (1 / 8) ^ 8 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  obtain ⟨n, M, hM, -, i1, i2⟩ := exterior_information (Q := N 1) (R₁ := core S (N 0))
    (A := core S (N 0 \ Nr)) (B₁ := N 2 \ N 1) (B₂ := N 3 \ N 2) (B₃ := N 4 \ N 3) (Z := (N 4)ᶜ)
    (f := m ^ 10) (p := p) (v := u ^ 8) hσ (hcR.trans hN0) (core_mono sdiff_subset) hp2
    (by rw [hf]; exact Nat.cast_le.mpr hpm) (by rw [hf]; linarith) hV₁ (by rw [hp']; exact e₁.trans he₁)
    hV₂ (by rw [hf']; exact e₂.trans he₂)
    (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
    (fun x hx => mem_compl.mpr fun h => (mem_sdiff.mp hx).2 (hN1 h))
    (fun x hx => mem_compl.mpr fun h => (mem_sdiff.mp hx).2 (hN2 (hN1 h)))
    (compl_subset_compl.mpr hN14)
    (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)
    (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (hN2 (mem_sdiff.mp h1).1))
    (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)
    (disjoint_left.mpr fun x h1 h2 => mem_compl.mp h2 (hN3 (hN2 (mem_sdiff.mp h1).1)))
    (disjoint_left.mpr fun x h1 h2 => mem_compl.mp h2 (mem_sdiff.mp h1).1)
    (by positivity) hu8 (b1.trans hv) (b2.trans hv) (b3.trans hv)
  rw [hf''] at i1 i2
  have hl : ∑ x ∈ core S (N 0) \ core S (N 0 \ Nr), Real.log (Fintype.card (S x)) ≤ Λ₀ := by
    refine (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => log_card_nonneg x).trans hL₀
    simp only [core, mem_sdiff, mem_filter] at hx
    tauto
  have hL0 : 0 ≤ ∑ x, Real.log (Fintype.card (S x)) := sum_log_card_nonneg univ
  have k1 := i1.trans (hnear hl hL0 hL hq (hδ hl hL0 hL))
  have k2 : 11 * (1 + ∑ x, Real.log (Fintype.card (S x))) * (m : ℝ) ^ (-(5 / 3) : ℝ) ≤
      100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ) := by
    calc 11 * (1 + ∑ x, Real.log (Fintype.card (S x))) * (m : ℝ) ^ (-(5 / 3) : ℝ)
        ≤ 11 * (Λ + Λ) * (4 * ε' ^ (1 / 2000 : ℝ)) := by gcongr
      _ = 88 * Λ * ε' ^ (1 / 2000 : ℝ) := by ring
      _ ≤ 100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ) := by
          have : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
          gcongr
          norm_num
  have k3 : Shielded₂ σ (N 1) (N 4)ᶜ (N 0) (N 0 \ Nr)
      (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ))
      (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)) := by
    refine ⟨Fin n, inferInstance, M, hM, ?_, ?_⟩
    · rw [infoAfter_core hσ]
      exact k1
    · rw [infoAfter_core hσ]
      exact i2.trans k2
  exact k3.mono hσ hN14 Subset.rfl hd0 hd0' Subset.rfl Subset.rfl

/-- Larger bounds hold as well. -/
theorem _root_.GibbsDepth.Reg.Shielded₂.weaken {e e' f f' : ℝ} (h : Shielded₂ σ Q E X X' e e') (h1 : e ≤ f)
    (h2 : e' ≤ f') : Shielded₂ σ Q E X X' f f' := by
  obtain ⟨κ, _, M, hM, k1, k2⟩ := h
  exact ⟨κ, _, M, hM, k1.trans h1, k2.trans h2⟩

theorem _root_.GibbsDepth.Reg.Shielded.weaken {e f : ℝ} (h : Shielded σ Q E X e) (h1 : e ≤ f) :
    Shielded σ Q E X f := by
  obtain ⟨κ, _, M, hM, k1⟩ := h
  exact ⟨κ, _, M, hM, k1.trans h1⟩

theorem max_rpow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ^ c ≤ a ^ c + b ^ c := by
  have h1 := Real.rpow_nonneg ha c
  have h2 := Real.rpow_nonneg hb c
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **Two scales: Markov bounds for nested regions give a measurement that shields.** Let
`N 0 ⊆ N 1 ⊆ N 2 ⊆ N 3 ⊆ N 4`. The information between `N j` and the outside of `N (j + 1)`, given the sites
in between, is at most `ε`. If the near sites in `Nr` are moved from `N j` into the conditioner, then it is at
most `ε'`. The near sites have log dimension at most `Λ₀`, and all sites at most `Λ`. Then one measurement of
the copies of `N 4` leaves at most the information
`1000 Λ₀² (1 + log Λ) ε^{1/14000} + 1000 Λ³ ε'^{1/14000}` between `N 0` and the paired complement of `N 4`.
For the part of `N 0` outside a set `D₀` that contains its near sites it leaves at most
`100 Λ³ ε'^{1/2000}`. This is Eq. (213). The memory is `N 1`, and the three belts of Eq. (209) are
`N (j + 1) \ N j` for `j = 1, 2, 3`. -/
theorem _root_.GibbsDepth.Reg.shielded₂_of_bufferInfo (hσ : IsDensity σ) (hN : ∀ j < 4, N j ⊆ N (j + 1))
    (hΛ₀ : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ) (hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (hL : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ) (hL₀ : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (hε : ∀ j < 4, bufferInfo σ (N j) (N (j + 1)) ≤ ε)
    (hε' : ∀ j < 4, bufferInfo σ (N j \ Nr) (N (j + 1)) ≤ ε') (hD₀ : N 0 ∩ Nr ⊆ D₀) :
    Shielded₂ σ (N 4) (N 4)ᶜ (N 0) (N 0 \ D₀)
      (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ))
      (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)) := by
  have h0 : 0 ≤ ε := (bufferInfo_nonneg hσ (hN 0 (by norm_num))).trans (hε 0 (by norm_num))
  have h0' : 0 ≤ ε' := (bufferInfo_nonneg hσ (sdiff_subset.trans (hN 0 (by norm_num)))).trans
    (hε' 0 (by norm_num))
  have hd : Disjoint (N 0) (N 4)ᶜ := disjoint_compl_right.mono_left ((hN 0 (by norm_num)).trans
    ((hN 1 (by norm_num)).trans ((hN 2 (by norm_num)).trans (hN 3 (by norm_num)))))
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg (hΛ₀.trans h01)
  have hΛ : 0 < Λ := by linarith
  refine Shielded₂.mono (X := N 0) (X' := N 0 \ Nr) hσ ?_ Subset.rfl Subset.rfl hd
    (hd.mono_left sdiff_subset) Subset.rfl fun x hx => ?_
  · refine Shielded₂.of_forall hσ disjoint_compl_right fun δ hδ => ?_
    set K := 1000 * Λ₀ ^ 2 * (1 + Real.log Λ) + 1000 * Λ ^ 3 + 100 * Λ ^ 3 with hK
    have hK0 : 0 < K := by positivity
    set t := min 1 (δ / K) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have hη : 0 < t ^ (14000 : ℝ) := Real.rpow_pos_of_pos ht0 _
    have e1 : (t ^ (14000 : ℝ)) ^ (1 / 14000 : ℝ) = t := by
      rw [← Real.rpow_mul ht0.le]; norm_num
    have e2 : (t ^ (14000 : ℝ)) ^ (1 / 2000 : ℝ) ≤ t := by
      rw [← Real.rpow_mul ht0.le]
      simpa using rpow_le_rpow_of_le_one ht0.le (min_le_left _ _) (b := 1) (a := 14000 * (1 / 2000))
        (by norm_num) (by norm_num)
    have hKt : K * t ≤ δ := by
      calc K * t ≤ K * (δ / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le
        _ = δ := mul_div_cancel₀ _ hK0.ne'
    have a1 := max_rpow_le (c := 1 / 14000) h0 hη.le
    have a2 := max_rpow_le (c := 1 / 14000) h0' hη.le
    have a3 := max_rpow_le (c := 1 / 2000) h0' hη.le
    rw [e1] at a1 a2
    refine (shielded₂_of_pos hσ hN hΛ₀ h01 hD hL hL₀ (lt_max_of_lt_right hη) (lt_max_of_lt_right hη)
      (fun j hj => (hε j hj).trans (le_max_left _ _))
      fun j hj => (hε' j hj).trans (le_max_left _ _)).weaken ?_ ?_
    · have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 1000 * Λ₀ ^ 2 * (1 + Real.log Λ))
      have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 1000 * Λ ^ 3)
      have b3 : 0 ≤ 100 * Λ ^ 3 * t := by positivity
      rw [hK] at hKt
      linarith
    · have b2 := mul_le_mul_of_nonneg_left (a3.trans (add_le_add_right e2 _))
        (by positivity : 0 ≤ 100 * Λ ^ 3)
      have b3 : 0 ≤ (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) + 1000 * Λ ^ 3) * t := by positivity
      rw [hK] at hKt
      linarith
  · have h1 := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h1.1, fun h2 => h1.2 (hD₀ (mem_inter.mpr ⟨h1.1, h2⟩))⟩

end TwoScales

end MarkovShields

/-! ### The separation theorem with one scale -/

namespace Sectors
open Reg
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The hypotheses of the separation theorem with one scale, with Markov bounds only.** In contrast to
`Sectors.Separated` there is no assumption on measurements. All bounds are for the Gibbs state of
`K_A⁻ + K_C`. -/
structure MarkovOne {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n)
    (Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ) (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ)
    (η η₀ H₀ Λ ε₀ : ℝ) : Prop extends g.Comparison Kp Km Kc η η₀ H₀ Λ where
  /-- `I(U : V | J) ≤ ε₀` for the whole overlap. -/
  markov_overlap : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀
  /-- For the privacy of the overlap `|v / H| ≤ 1`, with the memory `|v / H| ≤ 6`. -/
  markov_privacy : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-1) 1) (g.block i (-6) 6) ≤ ε₀
  /-- For the copies: the inside is `|v / H| ≤ 6`, the belts end at `|v / H| = 10`. -/
  markov_copies : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-10) 10) ≤ ε₀
  /-- For the step `k` of the sweep: the inside is between the belts `P_L` and `P_R`. -/
  markov_step : ∀ i, ∀ k < n, bufferInfo (g.gibbs Km Kc) (g.block i (v.p₁ k) (v.q₀ k))
    (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀
  /-- For the measurement in the step `k`: the inside is `P_R`, and the memory is the strip that is removed on
  the right. -/
  markov_detector : ∀ i, ∀ k < n, bufferInfo (g.gibbs Km Kc) (g.rim i (v.q₀ k) (v.q₁ k))
    (g.rim i (v.b (k + 1)) (v.b k)) ≤ ε₀

end Sectors

section MarkovOne
open Reg Separation MarkovShields
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels n} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {η η₀ H₀ Λ ε₀ : ℝ}

theorem MarkovShields.isDensity_gibbs (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) :
    IsDensity (g.gibbs Km Kc) :=
  isDensity_gibbsState ((isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm))

/-- The Markov bounds give the measurements that `Sectors.Separated` asks for. -/
theorem Sectors.MarkovOne.separated (h : g.MarkovOne v Kp Km Kc η η₀ H₀ Λ ε₀) :
    g.Separated v Kp Km Kc η η₀ H₀ Λ ε₀ (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) where
  toComparison := h.toComparison
  markov_overlap := h.markov_overlap
  markov_copies := h.markov_copies
  markov_step := h.markov_step
  privacy i := shielded_of_bufferInfo (isDensity_gibbs h.toComparison) (fun x hx => by
    rw [Sectors.mem_block] at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩) h.one_le h.dim_le (h.markov_privacy i)
  detector i k hk := shielded_of_bufferInfo (isDensity_gibbs h.toComparison) (fun x hx => by
    have := v.right_le k hk
    rw [Sectors.mem_rim] at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩) h.one_le h.dim_le (h.markov_detector i k hk)

theorem Sectors.MarkovOne.nonneg (h : g.MarkovOne v Kp Km Kc η η₀ H₀ Λ ε₀) : 0 ≤ ε₀ :=
  (bufferInfo_nonneg (isDensity_gibbs h.toComparison) fun x hx => by
    rw [Sectors.mem_V] at hx
    rw [Sectors.mem_C]
    linarith).trans h.markov_overlap

/-- A power of a product with a constant. -/
theorem MarkovShields.mul_rpow_le {a b x c : ℝ} (hx : 1 ≤ x) (hc : c ≤ 1) (ha : 0 ≤ a)
    (hb : a ^ c ≤ b) : (a * x) ^ c ≤ b * x := by
  rw [Real.mul_rpow ha (by linarith)]
  have h1 : x ^ c ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx hc
  exact mul_le_mul hb h1 (Real.rpow_nonneg (by linarith) _) ((Real.rpow_nonneg ha _).trans hb)

/-- `pressure_le_of_markovOne` with the better power of the cap `H₀` for the fields. -/
theorem pressure_le_of_markovOne' (h : g.MarkovOne v Kp Km Kc η η₀ H₀ Λ ε₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      1000 * Λ ^ 4 * (ε₀ ^ (1 / 8000 : ℝ) + 1 / 2 ^ n + 1 / √H₀) ≤
        pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have h0 := h.nonneg
  have hH := h.field_pos
  have p1 : Λ ≤ Λ ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have p2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have p3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have a1 : 0 ≤ ε₀ ^ (1 / 8000 : ℝ) := Real.rpow_nonneg h0 _
  have a2 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  have a3 : 0 ≤ 1 / √H₀ := by positivity
  by_cases h1 : ε₀ ≤ 1
  · have key := pressure_le_of_separated' h.separated (by positivity)
    have b1 : ε₀ ^ (1 / 6 : ℝ) ≤ ε₀ ^ (1 / 8000 : ℝ) :=
      rpow_le_rpow_of_le_one h0 h1 (by norm_num) (by norm_num)
    have b2 : ε₀ ^ (1 / 2000 : ℝ) ≤ ε₀ ^ (1 / 8000 : ℝ) :=
      rpow_le_rpow_of_le_one h0 h1 (by norm_num) (by norm_num)
    have b3 : (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) ^ (1 / 4 : ℝ) ≤ 4 * Λ * ε₀ ^ (1 / 8000 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0]
      have e1 : (1 / 2000 * (1 / 4) : ℝ) = 1 / 8000 := by norm_num
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ a1
      calc (100 * Λ ^ 3) ^ (1 / 4 : ℝ) ≤ ((4 * Λ) ^ 4) ^ (1 / 4 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            rw [mul_pow]
            exact mul_le_mul (by norm_num) p3 (by positivity) (by norm_num)
        _ = 4 * Λ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have c1 : 448 * Λ ^ 4 * ε₀ ^ (1 / 6 : ℝ) ≤ 448 * (Λ ^ 4 * ε₀ ^ (1 / 8000 : ℝ)) := by
      rw [mul_assoc]; gcongr
    have c2 : 2 * Λ * (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) ≤ 200 * (Λ ^ 4 * ε₀ ^ (1 / 8000 : ℝ)) := by
      calc 2 * Λ * (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) = 200 * (Λ ^ 4 * ε₀ ^ (1 / 2000 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have c3 : 48 * Λ ^ 2 * (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) ^ (1 / 4 : ℝ) ≤
        192 * (Λ ^ 4 * ε₀ ^ (1 / 8000 : ℝ)) := by
      calc 48 * Λ ^ 2 * (100 * Λ ^ 3 * ε₀ ^ (1 / 2000 : ℝ)) ^ (1 / 4 : ℝ)
          ≤ 48 * Λ ^ 2 * (4 * Λ * ε₀ ^ (1 / 8000 : ℝ)) := by gcongr
        _ = 192 * (Λ ^ 3 * ε₀ ^ (1 / 8000 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have c4 : 4 * Λ ^ 2 / 2 ^ n ≤ 4 * (Λ ^ 4 * (1 / 2 ^ n)) := by
      rw [show 4 * Λ ^ 2 / 2 ^ n = 4 * (Λ ^ 2 * (1 / 2 ^ n)) by ring]
      gcongr
    have c5 : 80 * Λ ^ 2 / √H₀ ≤ 80 * (Λ ^ 4 * (1 / √H₀)) := by
      rw [show 80 * Λ ^ 2 / √H₀ = 80 * (Λ ^ 2 * (1 / √H₀)) by ring]
      gcongr
    have q1 : 0 ≤ Λ ^ 4 * ε₀ ^ (1 / 8000 : ℝ) := by positivity
    have q2 : 0 ≤ Λ ^ 4 * (1 / 2 ^ n) := by positivity
    have q3 : 0 ≤ Λ ^ 4 * (1 / √H₀) := by positivity
    linarith
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ ε₀ ^ (1 / 8000 : ℝ) := Real.one_le_rpow (not_le.mp h1).le (by norm_num)
    have b2 : Λ ^ 4 * 1 ≤ Λ ^ 4 * (ε₀ ^ (1 / 8000 : ℝ) + 1 / 2 ^ n + 1 / √H₀) := by
      gcongr
      linarith
    linarith

/-- **The separation theorem with one scale and Markov hypotheses only.** This is
`pressure_le_of_separated` with the measurements from `shielded_of_bufferInfo`. -/
theorem pressure_le_of_markovOne (h : g.MarkovOne v Kp Km Kc η η₀ H₀ Λ ε₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      1000 * Λ ^ 4 * (ε₀ ^ (1 / 8000 : ℝ) + 1 / 2 ^ n + H₀ ^ (-(1 / 8000) : ℝ)) ≤
        pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hH := h.field_pos
  have a1 : 0 ≤ ε₀ ^ (1 / 8000 : ℝ) := Real.rpow_nonneg h.nonneg _
  have a2 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  rcases le_or_gt 1 H₀ with h1 | h1
  · refine le_trans ?_ (pressure_le_of_markovOne' h)
    have b1 : 1 / √H₀ ≤ H₀ ^ (-(1 / 8000) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hH.le]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    gcongr
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ H₀ ^ (-(1 / 8000) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH h1.le (by norm_num)
    have p1 : Λ ≤ Λ ^ 4 := le_self_pow₀ hΛ (by norm_num)
    have b2 : Λ ^ 4 * 1 ≤ Λ ^ 4 * (ε₀ ^ (1 / 8000 : ℝ) + 1 / 2 ^ n + H₀ ^ (-(1 / 8000) : ℝ)) := by
      gcongr
      linarith
    linarith

end MarkovOne

/-! ### The separation theorem with two scales -/

namespace SweepLevels
variable {n : ℕ} (v : SweepLevels n) (k j : ℕ)

/-- The left edge of the region number `j ≤ 4` of the measurement in the step `k`. The regions grow in four
equal steps from `P_R` for `j = 0` to the strip that is removed on the right for `j = 4`. -/
def lo : ℝ := v.q₀ k - j * ((v.q₀ k - v.b (k + 1)) / 4)

/-- The right edge of the region number `j ≤ 4` of the measurement in the step `k`. -/
def hi : ℝ := v.q₁ k + j * ((v.b k - v.q₁ k) / 4)

@[simp] theorem lo_zero : v.lo k 0 = v.q₀ k := by simp [lo]

@[simp] theorem hi_zero : v.hi k 0 = v.q₁ k := by simp [hi]

@[simp] theorem lo_four : v.lo k 4 = v.b (k + 1) := by
  rw [lo]; push_cast; ring

@[simp] theorem hi_four : v.hi k 4 = v.b k := by
  rw [hi]; push_cast; ring

/-- The distances of consecutive left edges. -/
theorem lo_succ : v.lo k j - v.lo k (j + 1) = (v.q₀ k - v.b (k + 1)) / 4 := by
  rw [lo, lo]; push_cast; ring

/-- The distances of consecutive right edges. -/
theorem hi_succ : v.hi k (j + 1) - v.hi k j = (v.b k - v.q₁ k) / 4 := by
  rw [hi, hi]; push_cast; ring

end SweepLevels

namespace Sectors
open Reg
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The region number `j ≤ 4` for the measurement in the step `k`: from the set `P_R` for `j = 0` to the strip
that is removed on the right for `j = 4`. -/
def detector {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) (k j : ℕ) : Finset W :=
  g.rim i (v.lo k j) (v.hi k j)

/-- The region number `j ≤ 4` for the privacy of the set `Q` in the sector `i`: from the part of `Q` in this
sector for `j = 0` to the sites with `|v / H| ≤ 6` for `j = 4`. In between are the sites with
`|v / H| ≤ j + 2`, as in Section 14.4. -/
def memory (g : Sectors W 𝒥) (Q : Finset W) (i : 𝒥) (j : ℕ) : Finset W :=
  if j = 0 then {x ∈ Q | g.sec x = i} else g.block i (-(j + 2)) (j + 2)

/-- **The hypotheses of the separation theorem with two scales, with Markov bounds only.** In contrast to
`Sectors.TwoScale` there is no assumption on measurements. The error `ε₀` is for all sites. The error `ε₀'` is
for the bounds in which the near sites `Nr` of the inside are moved into the conditioner. All bounds are for
the Gibbs state of `K_A⁻ + K_C`. The nested regions `N i j` for the privacy can be chosen freely between the
given ones for `j = 0` and `j = 4`, for example `N = g.memory Q`. -/
structure MarkovTwo {n₁ n₂ : ℕ} (g : Sectors W 𝒥) (v : SweepLevels (n₁ + n₂))
    (Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ) (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ)
    (Nr D₀ Q : Finset W) (N : 𝒥 → ℕ → Finset W) (η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' : ℝ) : Prop
    extends g.Comparison Kp Km Kc η η₀ H₀ Λ where
  near_one : 1 ≤ Λ₀
  near_size : Λ₀ ≤ Λ
  /-- The log dimension of the near sites. -/
  near_dim : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀
  /-- The log dimension of a single site. -/
  site_dim : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀
  sectors_one : 1 ≤ Λ₁
  sectors_size : Λ₁ ≤ Λ
  /-- The number of sectors. -/
  sectors_le : (Fintype.card 𝒥 : ℝ) ≤ Λ₁
  /-- `I(U : V | J)` for the whole overlap. -/
  markov_overlap : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀
  markov_overlap_far : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀'
  /-- For the copies: the inside is `|v / H| ≤ 6`, the belts end at `|v / H| = 10`. -/
  markov_copies : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-10) 10) ≤ ε₀
  markov_copies_far : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6 \ Nr) (g.block i (-10) 10) ≤ ε₀'
  /-- For the steps of the second group: the inside is between the full belts `P_L` and `P_R`. -/
  markov_full : ∀ i, ∀ k, n₁ ≤ k → k < n₁ + n₂ → bufferInfo (g.gibbs Km Kc)
    (g.block i (v.p₁ k) (v.q₀ k)) (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀
  /-- For all steps: only the far sites between the belts. -/
  markov_far : ∀ i, ∀ k < n₁ + n₂, bufferInfo (g.gibbs Km Kc)
    (g.block i (v.p₁ k) (v.q₀ k) \ Nr) (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀'
  /-- The nested regions for the privacy of `Q`. -/
  chain_zero : ∀ i, N i 0 = {x ∈ Q | g.sec x = i}
  chain_four : ∀ i, N i 4 = g.block i (-6) 6
  chain_sub : ∀ i, ∀ j < 4, N i j ⊆ N i (j + 1)
  /-- The near sites of `Q` belong to `D₀`. -/
  near_sub : Q ∩ Nr ⊆ D₀
  markov_privacy : ∀ i, ∀ j < 4, bufferInfo (g.gibbs Km Kc) (N i j) (N i (j + 1)) ≤ ε₀
  markov_privacy_far : ∀ i, ∀ j < 4, bufferInfo (g.gibbs Km Kc) (N i j \ Nr) (N i (j + 1)) ≤ ε₀'
  /-- For the measurements in the second group: the nested regions between `P_R` and the strip that is
  removed on the right. -/
  markov_detector : ∀ i, ∀ k, n₁ ≤ k → k < n₁ + n₂ → ∀ j < 4,
    bufferInfo (g.gibbs Km Kc) (g.detector v i k j) (g.detector v i k (j + 1)) ≤ ε₀
  markov_detector_far : ∀ i, ∀ k, n₁ ≤ k → k < n₁ + n₂ → ∀ j < 4,
    bufferInfo (g.gibbs Km Kc) (g.detector v i k j \ Nr) (g.detector v i k (j + 1)) ≤ ε₀'
  /-- For the measurements in the first group: only the far sites of `P_R`, and one belt. -/
  markov_detector_first : ∀ i, ∀ k < n₁, bufferInfo (g.gibbs Km Kc)
    (g.rim i (v.q₀ k) (v.q₁ k) \ Nr) (g.rim i (v.b (k + 1)) (v.b k)) ≤ ε₀'

end Sectors

section MarkovTwo
open Reg Separation SeparationTwoScale MarkovShields
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ Q M C₁ : Finset W} {N : 𝒥 → ℕ → Finset W}
  {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' η' : ℝ}

theorem Sectors.detector_zero {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) (k : ℕ) :
    g.detector v i k 0 = g.rim i (v.q₀ k) (v.q₁ k) := by
  rw [Sectors.detector, SweepLevels.lo_zero, SweepLevels.hi_zero]

theorem Sectors.detector_four {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) (k : ℕ) :
    g.detector v i k 4 = g.rim i (v.b (k + 1)) (v.b k) := by
  rw [Sectors.detector, SweepLevels.lo_four, SweepLevels.hi_four]

theorem Sectors.detector_subset {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) {k : ℕ} (hk : k < n)
    (j : ℕ) : g.detector v i k j ⊆ g.detector v i k (j + 1) := fun x hx => by
  have h1 := v.right_le k hk
  have h2 := v.lo_succ k j
  have h3 := v.hi_succ k j
  rw [Sectors.detector, Sectors.mem_rim] at hx ⊢
  exact ⟨hx.1, by linarith, by linarith⟩

theorem Sectors.MarkovTwo.nonneg (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀') :
    0 ≤ ε₀ ∧ 0 ≤ ε₀' := by
  have h1 := isDensity_gibbs h.toComparison
  have h2 : g.V ⊆ g.C := fun x hx => by
    rw [Sectors.mem_V] at hx
    rw [Sectors.mem_C]
    linarith
  exact ⟨(bufferInfo_nonneg h1 h2).trans h.markov_overlap,
    (bufferInfo_nonneg h1 (sdiff_subset.trans h2)).trans h.markov_overlap_far⟩

/-- The Markov bounds give the measurements that `Sectors.TwoScale` asks for. -/
theorem Sectors.MarkovTwo.twoScale (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀') :
    g.TwoScale v Kp Km Kc Nr D₀ Q η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀'
      (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε₀ ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε₀' ^ (1 / 14000 : ℝ))
      (100 * Λ ^ 3 * ε₀' ^ (1 / 2000 : ℝ)) where
  toComparison := h.toComparison
  near_one := h.near_one
  near_size := h.near_size
  near_dim := h.near_dim
  site_dim := h.site_dim
  sectors_one := h.sectors_one
  sectors_size := h.sectors_size
  sectors_le := h.sectors_le
  markov_overlap := h.markov_overlap
  markov_overlap_far := h.markov_overlap_far
  markov_copies := h.markov_copies
  markov_copies_far := h.markov_copies_far
  markov_full := h.markov_full
  markov_far := h.markov_far
  privacy i := by
    have h1 := shielded₂_of_bufferInfo (N := N i) (Nr := Nr) (D₀ := D₀) (isDensity_gibbs h.toComparison)
      (h.chain_sub i) h.near_one h.near_size h.site_dim h.dim_le h.near_dim (h.markov_privacy i)
      (h.markov_privacy_far i) (by
        rw [h.chain_zero]
        exact (inter_subset_inter_right (filter_subset _ _)).trans h.near_sub)
    rwa [h.chain_zero, h.chain_four] at h1
  detector_full i k hk hk' := by
    have h1 := shielded₂_of_bufferInfo (N := g.detector v i k) (Nr := Nr) (D₀ := Nr)
      (isDensity_gibbs h.toComparison) (fun j _ => g.detector_subset v i hk' j) h.near_one h.near_size
      h.site_dim h.dim_le h.near_dim (h.markov_detector i k hk hk') (h.markov_detector_far i k hk hk')
      inter_subset_right
    rw [g.detector_zero, g.detector_four] at h1
    exact h1.one
  detector_far i k hk := shielded_of_bufferInfo (isDensity_gibbs h.toComparison)
    (sdiff_subset.trans fun x hx => by
      have := v.right_le k (by omega)
      rw [Sectors.mem_rim] at hx ⊢
      exact ⟨hx.1, by linarith, by linarith⟩) h.one_le h.dim_le (h.markov_detector_first i k hk)

/-- The near sites contribute at most `2 Λ₀`, so the error `ε₀` can be replaced by `ε₀' + 2 Λ₀`. -/
theorem Sectors.MarkovTwo.capped (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀') :
    g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ (min ε₀ (ε₀' + 2 * Λ₀)) ε₀' := by
  have key : ∀ {X Y : Finset W}, X ⊆ Y → bufferInfo (g.gibbs Km Kc) X Y ≤ ε₀ →
      bufferInfo (g.gibbs Km Kc) (X \ Nr) Y ≤ ε₀' →
      bufferInfo (g.gibbs Km Kc) X Y ≤ min ε₀ (ε₀' + 2 * Λ₀) := fun hX h1 h2 =>
    le_min h1 ((bufferInfo_le_add (isDensity_gibbs h.toComparison) Nr hX).trans
      (by linarith [h.near_dim]))
  have hb : ∀ i k, k < n₁ + n₂ → g.block i (v.p₁ k) (v.q₀ k) ⊆ g.block i (v.p₀ k) (v.q₁ k) := by
    intro i k hk x hx
    have h1 := v.left_le k hk
    have h2 := v.right_le k hk
    rw [Sectors.mem_block] at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩
  exact
  { h with
    markov_overlap := key (fun x hx => by
      rw [Sectors.mem_V] at hx
      rw [Sectors.mem_C]
      linarith) h.markov_overlap h.markov_overlap_far
    markov_copies := fun i => key (fun x hx => by
      rw [Sectors.mem_block] at hx ⊢
      exact ⟨hx.1, by linarith, by linarith⟩) (h.markov_copies i) (h.markov_copies_far i)
    markov_full := fun i k hk hk' => key (hb i k hk') (h.markov_full i k hk hk') (h.markov_far i k hk')
    markov_privacy := fun i j hj => key (h.chain_sub i j hj) (h.markov_privacy i j hj)
      (h.markov_privacy_far i j hj)
    markov_detector := fun i k hk hk' j hj => key (g.detector_subset v i hk' j)
      (h.markov_detector i k hk hk' j hj) (h.markov_detector_far i k hk hk' j hj) }

end MarkovTwo

section PressureTwo
open Reg Separation SeparationTwoScale MarkovShields

/-- A small power of a number of size at most `3 t`. -/
theorem MarkovShields.rpow_le_of_le {x t a b : ℝ} (h0 : 0 ≤ x) (ht : 1 ≤ t) (hx : x ≤ 3 * t) (hb : 0 < b)
    (hab : b ≤ a) (ha : a ≤ 1) : x ^ a ≤ 3 * t * x ^ b := by
  have h1 : 0 ≤ x ^ b := Real.rpow_nonneg h0 _
  rcases le_or_gt x 1 with h | h
  · exact (rpow_le_rpow_of_le_one h0 h hb hab).trans (le_mul_of_one_le_left h1 (by linarith))
  · have h2 : 1 ≤ x ^ b := Real.one_le_rpow h.le hb.le
    have h3 : x ^ a ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le h.le ha
    exact (h3.trans hx).trans (le_mul_of_one_le_right (by linarith) h2)

/-- The errors of `pressure_le_of_twoScale'` with the measurements from the Markov bounds. -/
theorem MarkovShields.two_scale_sum {n₁ n₂ : ℕ} {Λ Λ₀ Λ₁ ε ε' η' H : ℝ} (h0 : 1 ≤ Λ₀) (h01 : Λ₀ ≤ Λ)
    (h1 : 1 ≤ Λ₁) (h11 : Λ₁ ≤ Λ) (hε : 0 ≤ ε) (hε3 : ε ≤ 3 * Λ₀) (hε' : 0 ≤ ε') (hε1 : ε' ≤ 1)
    (hη : 0 ≤ η') (hH : 0 < H) :
    Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) +
        2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ))) +
      Λ₁ * (1568 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ) + 2 * (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ))) +
      42 * (η' + Λ₀ * (Λ₁ * √(2 * (1000 * Λ₀ ^ 2 * (1 + Real.log Λ) * ε ^ (1 / 14000 : ℝ) +
          1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ)))) ^ (1 / 4 : ℝ) +
        2 * Λ * √(Λ₁ * √(2 * (100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)))) + 4 * Λ ^ 2 / √H) ≤
      8000 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε' ^ (1 / 112000 : ℝ) + 1 / √H)) := by
  have hΛ : 1 ≤ Λ := h0.trans h01
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  set ℓ := 1 + Real.log Λ with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  set a := ε ^ (1 / 112000 : ℝ) with ha
  set b := ε' ^ (1 / 112000 : ℝ) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hε _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hε' _
  have p3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have p2 : 1 ≤ Λ₀ ^ 2 * ℓ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h0) hℓ1
  have p34 : Λ₀ ^ 3 ≤ Λ₀ ^ 4 := pow_le_pow_right₀ h0 (by norm_num)
  have p25 : Λ ^ 2 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
  have p45 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
  have q14 : Λ₁ * Λ ^ 3 ≤ Λ ^ 5 := by
    calc Λ₁ * Λ ^ 3 ≤ Λ * Λ ^ 3 := by gcongr
      _ = Λ ^ 4 := by ring
      _ ≤ Λ ^ 5 := p45
  set e := 1000 * Λ₀ ^ 2 * ℓ * ε ^ (1 / 14000 : ℝ) + 1000 * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ) with he
  set e' := 100 * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ) with he'
  have r1 : 0 ≤ ε ^ (1 / 14000 : ℝ) := Real.rpow_nonneg hε _
  have r2 : 0 ≤ ε' ^ (1 / 14000 : ℝ) := Real.rpow_nonneg hε' _
  have r3 : 0 ≤ ε' ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hε' _
  have he0 : 0 ≤ e := by positivity
  have he0' : 0 ≤ e' := by positivity
  -- powers of the errors
  have b1 : ε ^ (1 / 6 : ℝ) ≤ 3 * Λ₀ * a := rpow_le_of_le hε h0 hε3 (by norm_num) (by norm_num) (by norm_num)
  have b2 : ε ^ (1 / 14000 : ℝ) ≤ 3 * Λ₀ * a :=
    rpow_le_of_le hε h0 hε3 (by norm_num) (by norm_num) (by norm_num)
  have b3 : ε' ^ (1 / 14000 : ℝ) ≤ b := rpow_le_rpow_of_le_one hε' hε1 (by norm_num) (by norm_num)
  have b4 : ε' ^ (1 / 6 : ℝ) ≤ b := rpow_le_rpow_of_le_one hε' hε1 (by norm_num) (by norm_num)
  have b5 : ε' ^ (1 / 2000 : ℝ) ≤ b := rpow_le_rpow_of_le_one hε' hε1 (by norm_num) (by norm_num)
  have b6 : (1000 : ℝ) ^ (1 / 8 : ℝ) ≤ 3 := by
    calc (1000 : ℝ) ^ (1 / 8 : ℝ) ≤ (3 ^ 8) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have b7 : (100 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    calc (100 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have b8 : e ^ (1 / 8 : ℝ) ≤ 3 * (Λ₀ ^ 2 * ℓ) * a + 3 * Λ ^ 3 * b := by
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans
      (add_le_add ?_ ?_)
    · rw [Real.mul_rpow (by positivity) r1, ← Real.rpow_mul hε,
        show (1 / 14000 * (1 / 8) : ℝ) = 1 / 112000 by norm_num, mul_assoc 1000]
      exact mul_le_mul_of_nonneg_right (mul_rpow_le p2 (by norm_num) (by norm_num) b6) ha0
    · rw [Real.mul_rpow (by positivity) r2, ← Real.rpow_mul hε',
        show (1 / 14000 * (1 / 8) : ℝ) = 1 / 112000 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_rpow_le p3 (by norm_num) (by norm_num) b6) hb0
  have b9 : e' ^ (1 / 4 : ℝ) ≤ 4 * Λ ^ 3 * b := by
    rw [he', Real.mul_rpow (by positivity) r3, ← Real.rpow_mul hε']
    exact mul_le_mul (mul_rpow_le p3 (by norm_num) (by norm_num) b7)
      (rpow_le_rpow_of_le_one hε' hε1 (by norm_num) (by norm_num)) (Real.rpow_nonneg hε' _) (by positivity)
  -- the terms
  set A := Λ₁ * Λ₀ ^ 4 * ℓ * a with hA
  set B := Λ ^ 5 * b with hB
  have t0 : Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂) ≤ 8 * (Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂)) := by
    have e1 : 8 * (Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂)) =
        Λ₁ * ((8 * (Λ / 2 ^ n₁) + 8 * Λ₀) / 2 ^ n₂) := by ring
    rw [e1, mul_div_assoc]
    have : 0 ≤ Λ / 2 ^ n₁ := by positivity
    gcongr
    norm_num
  have t1 : Λ₁ * (448 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ)) ≤ 1344 * A := by
    calc Λ₁ * (448 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ)) ≤ Λ₁ * (448 * Λ₀ ^ 3 * (3 * Λ₀ * a)) := by gcongr
      _ = 1344 * (Λ₁ * Λ₀ ^ 4 * 1 * a) := by ring
      _ ≤ 1344 * (Λ₁ * Λ₀ ^ 4 * ℓ * a) := by gcongr
  have t2 : Λ₁ * (2 * e) ≤ 6000 * A + 2000 * B := by
    calc Λ₁ * (2 * e) = 2000 * (Λ₁ * Λ₀ ^ 2 * ℓ * ε ^ (1 / 14000 : ℝ)) +
          2000 * (Λ₁ * Λ ^ 3 * ε' ^ (1 / 14000 : ℝ)) := by rw [he]; ring
      _ ≤ 2000 * (Λ₁ * Λ₀ ^ 2 * ℓ * (3 * Λ₀ * a)) + 2000 * (Λ ^ 5 * b) := by gcongr
      _ = 6000 * (Λ₁ * Λ₀ ^ 3 * ℓ * a) + 2000 * (Λ ^ 5 * b) := by ring
      _ ≤ 6000 * (Λ₁ * Λ₀ ^ 4 * ℓ * a) + 2000 * (Λ ^ 5 * b) := by gcongr
  have t3 : Λ₁ * (1568 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ)) ≤ 1568 * B := by
    calc Λ₁ * (1568 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ)) = 1568 * (Λ₁ * Λ ^ 3 * ε' ^ (1 / 6 : ℝ)) := by ring
      _ ≤ 1568 * (Λ ^ 5 * b) := by gcongr
  have t4 : Λ₁ * (2 * e') ≤ 200 * B := by
    calc Λ₁ * (2 * e') = 200 * (Λ₁ * Λ ^ 3 * ε' ^ (1 / 2000 : ℝ)) := by rw [he']; ring
      _ ≤ 200 * (Λ ^ 5 * b) := by gcongr
  have t5 : Λ₀ * (Λ₁ * √(2 * e)) ^ (1 / 4 : ℝ) ≤ 4 * A + 4 * B := by
    have q : Λ₀ * Λ₁ * Λ ^ 3 ≤ Λ ^ 5 := by
      calc Λ₀ * Λ₁ * Λ ^ 3 ≤ Λ * Λ * Λ ^ 3 := by gcongr
        _ = Λ ^ 5 := by ring
    calc Λ₀ * (Λ₁ * √(2 * e)) ^ (1 / 4 : ℝ) ≤ Λ₀ * (6 / 5 * (Λ₁ * e ^ (1 / 8 : ℝ))) := by
          gcongr
          exact rpow_defect_le h1 he0
      _ ≤ Λ₀ * (6 / 5 * (Λ₁ * (3 * (Λ₀ ^ 2 * ℓ) * a + 3 * Λ ^ 3 * b))) := by gcongr
      _ = 18 / 5 * (Λ₁ * Λ₀ ^ 3 * ℓ * a) + 18 / 5 * (Λ₀ * Λ₁ * Λ ^ 3 * b) := by ring
      _ ≤ 4 * (Λ₁ * Λ₀ ^ 4 * ℓ * a) + 4 * (Λ ^ 5 * b) := by gcongr <;> norm_num
  have t6 : 2 * Λ * √(Λ₁ * √(2 * e')) ≤ 10 * B := by
    calc 2 * Λ * √(Λ₁ * √(2 * e')) ≤ 2 * Λ * (6 / 5 * (Λ₁ * e' ^ (1 / 4 : ℝ))) := by
          gcongr
          exact sqrt_defect_le h1 he0'
      _ ≤ 2 * Λ * (6 / 5 * (Λ * (4 * Λ ^ 3 * b))) := by gcongr
      _ = 48 / 5 * (Λ ^ 5 * b) := by ring
      _ ≤ 10 * (Λ ^ 5 * b) := by gcongr; norm_num
  have t7 : 4 * Λ ^ 2 / √H ≤ 4 * (Λ ^ 5 * (1 / √H)) := by
    rw [show 4 * Λ ^ 2 / √H = 4 * (Λ ^ 2 * (1 / √H)) by ring]
    gcongr
  have s1 : 0 ≤ A := by positivity
  have s2 : 0 ≤ B := by positivity
  have s3 : 0 ≤ Λ ^ 5 * (1 / √H) := by positivity
  have s4 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) := by positivity
  have f1 : Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂ + 448 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) + 2 * e) =
      Λ₁ * ((4 * Λ / 2 ^ n₁ + 8 * Λ₀) / 2 ^ n₂) + Λ₁ * (448 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ)) +
        Λ₁ * (2 * e) := by ring
  have f2 : Λ₁ * (1568 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ) + 2 * e') =
      Λ₁ * (1568 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ)) + Λ₁ * (2 * e') := by ring
  rw [f1, f2, mul_add (Λ ^ 5)]
  linarith

variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels (n₁ + n₂)} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {Nr D₀ Q M C₁ : Finset W} {N : 𝒥 → ℕ → Finset W}
  {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' η' : ℝ}

/-- `pressure_le_of_markovTwo` with the better power of the cap `H₀` for the fields. -/
theorem pressure_le_of_markovTwo' (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀')
    (hMC : M ⊆ g.C) (hC₁ : C₁ ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {KM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ}
    {K' : Matrix (Reg.Part S C₁) (Reg.Part S C₁) ℂ}
    (hs : StripSplit hMC hC₁ (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      8000 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hH := h.field_pos
  obtain ⟨h0, h0'⟩ := h.nonneg
  have hη' : 0 ≤ η' := by
    have h1 := hs.joint 0 isHermitian_zero (by simpa using h.field_pos.le)
    rw [map_zero, sub_zero] at h1
    exact FieldsToPressure.joint_loss_nonneg hs.herm hs.herm' h1
  have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
  have a1 : 0 ≤ ε₀ ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0 _
  have a2 : 0 ≤ ε₀' ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0' _
  have a3 : 0 ≤ 1 / √H₀ := by positivity
  by_cases h1 : ε₀' ≤ 1
  · have hm := h.capped
    have hm0 : 0 ≤ min ε₀ (ε₀' + 2 * Λ₀) := hm.nonneg.1
    have key := pressure_le_of_twoScale' hm.twoScale hMC hC₁ hJQ hQM hDQ hQ hs (by positivity)
      (by positivity)
    have k1 := two_scale_sum (n₁ := n₁) (n₂ := n₂) hΛ₀ h.near_size hΛ₁ h.sectors_size hm0
      ((min_le_right _ _).trans (by linarith)) h0' h1 hη' hH
    have k2 : min ε₀ (ε₀' + 2 * Λ₀) ^ (1 / 112000 : ℝ) ≤ ε₀ ^ (1 / 112000 : ℝ) :=
      Real.rpow_le_rpow hm0 (min_le_left _ _) (by norm_num)
    have k3 : Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * min ε₀ (ε₀' + 2 * Λ₀) ^ (1 / 112000 : ℝ) ≤
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by gcongr
    linarith
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ ε₀' ^ (1 / 112000 : ℝ) := Real.one_le_rpow (not_le.mp h1).le (by norm_num)
    have p1 : Λ ≤ Λ ^ 5 := le_self_pow₀ hΛ (by norm_num)
    have b2 : Λ ^ 5 * 1 ≤ Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀) := by
      gcongr
      linarith
    have b3 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) := by positivity
    have b4 : 0 ≤ Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by positivity
    linarith

/-- **The separation theorem with two scales and Markov hypotheses only.** This is `pressure_le_of_twoScale'`
with the measurements from `shielded₂_of_bufferInfo` and `shielded_of_bufferInfo`. The coefficient of the
error `ε₀` for all sites has only powers of `Λ₀` and `Λ₁` and the logarithm of `Λ`. -/
theorem pressure_le_of_markovTwo (h : g.MarkovTwo v Kp Km Kc Nr D₀ Q N η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀')
    (hMC : M ⊆ g.C) (hC₁ : C₁ ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQ : ∀ x ∈ Q, g.lev x ≤ 6) {KM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ}
    {K' : Matrix (Reg.Part S C₁) (Reg.Part S C₁) ℂ}
    (hs : StripSplit hMC hC₁ (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      8000 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + H₀ ^ (-(1 / 112000) : ℝ))) ≤
          pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ₀ := h.near_one
  have hΛ₁ := h.sectors_one
  have hH := h.field_pos
  obtain ⟨h0, h0'⟩ := h.nonneg
  rcases le_or_gt 1 H₀ with h1 | h1
  · refine le_trans ?_ (pressure_le_of_markovTwo' h hMC hC₁ hJQ hQM hDQ hQ hs)
    have b1 : 1 / √H₀ ≤ H₀ ^ (-(1 / 112000) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hH.le]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    gcongr
  · have key := crude_le h.toComparison
    have hη' : 0 ≤ η' := by
      have h1 := hs.joint 0 isHermitian_zero (by simpa using h.field_pos.le)
      rw [map_zero, sub_zero] at h1
      exact FieldsToPressure.joint_loss_nonneg hs.herm hs.herm' h1
    have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
    have a1 : 0 ≤ ε₀ ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0 _
    have a2 : 0 ≤ ε₀' ^ (1 / 112000 : ℝ) := Real.rpow_nonneg h0' _
    have b1 : 1 ≤ H₀ ^ (-(1 / 112000) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH h1.le (by norm_num)
    have p1 : Λ ≤ Λ ^ 5 := le_self_pow₀ hΛ (by norm_num)
    have b2 : Λ ^ 5 * 1 ≤ Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + H₀ ^ (-(1 / 112000) : ℝ)) := by
      gcongr
      linarith
    have b3 : 0 ≤ Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) := by positivity
    have b4 : 0 ≤ Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) := by positivity
    linarith

end PressureTwo

/-! ### The gaps between the levels -/

namespace SweepLevels

/-- **The gaps in the step `k` of a sweep.** All regions of the step have levels at most `20`, and consecutive
edges of the nested regions have a distance of at least `d`: the edges of the belts `P_L` and `P_R`, and the
edges `v.lo k j` and `v.hi k j` of the regions for the measurement. -/
structure StepGap {n : ℕ} (v : SweepLevels n) (k : ℕ) (d : ℝ) : Prop where
  high : v.b k ≤ 20
  left : v.p₀ k + d ≤ v.p₁ k
  right : v.q₀ k + d ≤ v.q₁ k
  lo_gap : ∀ j, v.lo k (j + 1) + d ≤ v.lo k j
  hi_gap : ∀ j, v.hi k j + d ≤ v.hi k (j + 1)

theorem StepGap.mono {n k : ℕ} {v : SweepLevels n} {d d' : ℝ} (h : v.StepGap k d) (hd : d' ≤ d) :
    v.StepGap k d' where
  high := h.high
  left := by linarith [h.left]
  right := by linarith [h.right]
  lo_gap j := by linarith [h.lo_gap j]
  hi_gap j := by linarith [h.hi_gap j]

/-- The gaps for the levels with given edges of the intervals. The strip that is removed on the left has at
least the width `3 d`, and the one on the right at least the width `9 d`. -/
theorem stepGap_ofEdges {n k : ℕ} {a b : ℕ → ℝ} (h0 : a 0 = -10) (h1 : a n ≤ 1) (h2 : 10 ≤ b n)
    (ha : ∀ k < n, a k ≤ a (k + 1)) (hb : ∀ k < n, b (k + 1) ≤ b k) {d : ℝ} (hk : b k ≤ 20)
    (h3 : a k + 3 * d ≤ a (k + 1)) (h4 : b (k + 1) + 9 * d ≤ b k) :
    (ofEdges a b h0 h1 h2 ha hb).StepGap k d where
  high := hk
  left := by simp only [ofEdges]; linarith
  right := by simp only [ofEdges]; linarith
  lo_gap j := by
    have h := (ofEdges a b h0 h1 h2 ha hb).lo_succ k j
    simp only [ofEdges] at h ⊢
    linarith
  hi_gap j := by
    have h := (ofEdges a b h0 h1 h2 ha hb).hi_succ k j
    simp only [ofEdges] at h ⊢
    linarith

/-- **The gaps for `n` equal steps** are at least `2 / (3 n)`. -/
theorem stepGap_uniform {n k : ℕ} (hk : k < n) : (uniform n).StepGap k (2 / (3 * n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have h1 : 0 < 1 / (n : ℝ) := by positivity
  have e1 : ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n := by push_cast; ring
  have e2 : (2 : ℝ) / (3 * n) = 2 / 3 * (1 / n) := by rw [div_mul_div_comm, mul_one]
  have h2 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  refine stepGap_ofEdges _ _ _ _ _ ?_ ?_ ?_
  · linarith
  · rw [e1, e2]; linarith
  · rw [e1, e2]; linarith

theorem groupPos_nonneg (n₁ n₂ k : ℕ) : 0 ≤ groupPos n₁ n₂ k := by
  rw [groupPos]
  split_ifs <;> positivity

/-- The width of a step of the second group is at least `1 / n₂`, also without a first group. -/
theorem le_groupPos_succ_of_ge {n₁ n₂ k : ℕ} (hk : n₁ ≤ k) :
    1 / (n₂ : ℝ) ≤ groupPos n₁ n₂ (k + 1) - groupPos n₁ n₂ k := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | h0
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [groupPos, groupPos, if_neg (by norm_num), if_pos le_rfl]
      simp
    · refine le_of_eq (Eq.symm ?_)
      rw [groupPos, groupPos, if_neg (by omega), if_neg (by omega), Nat.sub_zero, Nat.sub_zero]
      push_cast
      ring
  · exact (groupPos_succ_of_ge h0 hk).ge

/-- **The gaps in the first group** of the sweep of Section 14.6 are at least `1 / (3 n₁)`. -/
theorem stepGap_twoGroups_first (n₂ : ℕ) {n₁ k : ℕ} (hk : k < n₁) :
    (twoGroups n₁ n₂).StepGap k (1 / (3 * n₁)) := by
  have h1 := groupPos_succ_of_lt (n₂ := n₂) hk
  have h2 := groupPos_nonneg n₁ n₂ k
  have h3 : 0 ≤ 1 / (n₁ : ℝ) := by positivity
  have e : (1 : ℝ) / (3 * n₁) = 1 / 3 * (1 / n₁) := by rw [div_mul_div_comm, mul_one]
  refine stepGap_ofEdges _ _ _ _ _ ?_ ?_ ?_
  · linarith
  · rw [e]; linarith
  · rw [e]; linarith

/-- **The gaps in the second group** of the sweep of Section 14.6 are at least `1 / (3 n₂)`. -/
theorem stepGap_twoGroups_second (n₂ : ℕ) {n₁ k : ℕ} (hk : n₁ ≤ k) :
    (twoGroups n₁ n₂).StepGap k (1 / (3 * n₂)) := by
  have h1 := le_groupPos_succ_of_ge (n₂ := n₂) hk
  have h2 := groupPos_nonneg n₁ n₂ k
  have h3 : 0 ≤ 1 / (n₂ : ℝ) := by positivity
  have e : (1 : ℝ) / (3 * n₂) = 1 / 3 * (1 / n₂) := by rw [div_mul_div_comm, mul_one]
  refine stepGap_ofEdges _ _ _ _ _ ?_ ?_ ?_
  · linarith
  · rw [e]; linarith
  · rw [e]; linarith

/-- The gaps in both groups. -/
theorem stepGap_twoGroups (n₁ n₂ k : ℕ) :
    (twoGroups n₁ n₂).StepGap k (min (1 / (3 * n₁)) (1 / (3 * n₂))) := by
  rcases lt_or_ge k n₁ with hk | hk
  · exact (stepGap_twoGroups_first n₂ hk).mono (min_le_left _ _)
  · exact (stepGap_twoGroups_second n₂ hk).mono (min_le_right _ _)

end SweepLevels

/-! ### Markov bounds from level gaps -/

namespace MarkovShields

section Subset
variable {W 𝒥 : Type} [Fintype W] [DecidableEq 𝒥] {g : Sectors W 𝒥} {i : 𝒥} {α₀ α₁ β₀ β₁ : ℝ}

theorem block_subset (h1 : α₀ ≤ α₁) (h2 : β₁ ≤ β₀) : g.block i α₁ β₁ ⊆ g.block i α₀ β₀ := fun x hx => by
  rw [Sectors.mem_block] at hx ⊢
  exact ⟨hx.1, by linarith, by linarith⟩

theorem rim_subset (h1 : α₀ ≤ α₁) (h2 : β₁ ≤ β₀) : g.rim i α₁ β₁ ⊆ g.rim i α₀ β₀ := fun x hx => by
  rw [Sectors.mem_rim] at hx ⊢
  exact ⟨hx.1, by linarith, by linarith⟩

theorem rim_subset_block (h1 : α₀ ≤ α₁) (h2 : β₁ ≤ β₀) : g.rim i α₁ β₁ ⊆ g.block i α₀ β₀ := fun x hx => by
  rw [Sectors.mem_rim] at hx
  rw [Sectors.mem_block]
  exact ⟨hx.1, by linarith, by linarith⟩

end Subset

theorem one_div_three_mul_le (n : ℕ) : 1 / (3 * (n : ℝ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    linarith

theorem two_div_three_mul_le (n : ℕ) : 2 / (3 * (n : ℝ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    linarith

end MarkovShields

namespace Sectors
open Reg MarkovShields
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] {g : Sectors W 𝒥} {i : 𝒥} {N N' Q X Nr D₀ : Finset W}
  {d α₀ α₁ β₀ β₁ : ℝ}

/-- **A level gap of at least `d` between `N` and the outside of `N'`.** The levels of a site in `N` and of a
site outside `N'` in the same sector differ by at least `d`. Sites in other sectors are not considered. -/
def Gap (g : Sectors W 𝒥) (d : ℝ) (N N' : Finset W) : Prop :=
  ∀ x ∈ N, ∀ y ∉ N', g.sec y = g.sec x → d ≤ |g.lev x - g.lev y|

theorem Gap.mono (h : g.Gap d N N') (hX : X ⊆ N) : g.Gap d X N' := fun x hx => h x (hX hx)

theorem gap_block (h1 : α₀ + d ≤ α₁) (h2 : β₁ + d ≤ β₀) :
    g.Gap d (g.block i α₁ β₁) (g.block i α₀ β₀) := by
  intro x hx y hy hs
  rw [mem_block] at hx hy
  have h3 : ¬ (α₀ ≤ g.lev y ∧ g.lev y ≤ β₀) := fun h => hy ⟨hs.trans hx.1, h⟩
  rw [le_abs]
  rcases not_and_or.mp h3 with h | h
  · exact Or.inl (by linarith [not_le.mp h])
  · exact Or.inr (by linarith [not_le.mp h])

theorem gap_rim (h1 : α₀ + d ≤ α₁) (h2 : β₁ + d ≤ β₀) : g.Gap d (g.rim i α₁ β₁) (g.rim i α₀ β₀) := by
  intro x hx y hy hs
  rw [mem_rim] at hx hy
  have h3 : ¬ (α₀ < g.lev y ∧ g.lev y ≤ β₀) := fun h => hy ⟨hs.trans hx.1, h⟩
  rw [le_abs]
  rcases not_and_or.mp h3 with h | h
  · exact Or.inl (by linarith [not_lt.mp h])
  · exact Or.inr (by linarith [not_le.mp h])

theorem memory_zero (g : Sectors W 𝒥) (Q : Finset W) (i : 𝒥) :
    g.memory Q i 0 = {x ∈ Q | g.sec x = i} := if_pos rfl

theorem memory_succ (g : Sectors W 𝒥) (Q : Finset W) (i : 𝒥) (j : ℕ) :
    g.memory Q i (j + 1) = g.block i (-(j + 3)) (j + 3) := by
  rw [memory, if_neg (Nat.succ_ne_zero j)]
  push_cast
  congr 1 <;> ring

theorem memory_four (g : Sectors W 𝒥) (Q : Finset W) (i : 𝒥) : g.memory Q i 4 = g.block i (-6) 6 := by
  rw [memory_succ]
  norm_num

/-- The regions for the privacy of a set `Q` with levels in `[-1, 2]` are nested with level gaps of at least
one. -/
theorem memory_gap (hQ : ∀ x ∈ Q, -1 ≤ g.lev x ∧ g.lev x ≤ 2) (i : 𝒥) (j : ℕ) :
    g.memory Q i j ⊆ g.memory Q i (j + 1) ∧ g.Gap 1 (g.memory Q i j) (g.memory Q i (j + 1)) := by
  have h0 : {x ∈ Q | g.sec x = i} ⊆ g.block i (-1) 2 := fun x hx => by
    rw [mem_filter] at hx
    rw [mem_block]
    exact ⟨hx.2, hQ x hx.1⟩
  rcases j with - | j
  · rw [memory_zero, memory_succ]
    push_cast
    exact ⟨h0.trans (block_subset (by norm_num) (by norm_num)),
      (gap_block (by norm_num) (by norm_num)).mono h0⟩
  · rw [memory_succ, memory_succ]
    push_cast
    exact ⟨block_subset (by linarith) (by linarith), gap_block (by linarith) (by linarith)⟩

end Sectors

section Gaps
open Reg Separation SeparationTwoScale MarkovShields
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n n₁ n₂ : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ} {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
  {Nr D₀ Q M C₁ : Finset W} {η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' η' d d' : ℝ}

/-- **The Markov hypotheses for one scale from level gaps.** Suppose that all level gaps of the sweep are at
least `d`. Then it is enough to know the Markov bound for the whole overlap, and the one for all nested
regions `N ⊆ N'` with levels in `[-10, 20]` in one sector that have a level gap of at least `d`. -/
theorem Sectors.MarkovOne.of_gaps {v : SweepLevels n} (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) (hd : d ≤ 1)
    (hv : ∀ k < n, v.StepGap k d) (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap d N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀) : g.MarkovOne v Kp Km Kc η η₀ H₀ Λ ε₀ where
  toComparison := h
  markov_overlap := hUV
  markov_privacy i := hM i _ _ (block_subset (by norm_num) (by norm_num))
    (block_subset (by norm_num) (by norm_num)) (Sectors.gap_block (by linarith) (by linarith))
  markov_copies i := hM i _ _ (block_subset (by norm_num) (by norm_num))
    (block_subset (by norm_num) (by norm_num)) (Sectors.gap_block (by linarith) (by linarith))
  markov_step i k hk := by
    have h1 := v.left_le k hk
    have h2 := v.right_le k hk
    have h3 := v.neg_ten_le hk.le
    have h4 := (hv k hk).high
    exact hM i _ _ (block_subset (by linarith) (by linarith))
      (block_subset (by linarith) (by linarith)) (Sectors.gap_block (hv k hk).left (hv k hk).right)
  markov_detector i k hk := by
    have h2 := v.right_le k hk
    have h3 := v.ten_le (k := k + 1) hk
    have h4 := (hv k hk).high
    have h5 := v.lo_succ k 0
    have h6 := v.hi_succ k 0
    have h7 := (hv k hk).lo_gap 0
    have h8 := (hv k hk).hi_gap 0
    exact hM i _ _ (rim_subset (by linarith) (by linarith))
      (rim_subset_block (by linarith) (by linarith))
      (Sectors.gap_rim (by linarith) (by linarith))

/-- **The Markov hypotheses for two scales from level gaps.** The set `Q` has levels in `[-1, 2]`. All level
gaps are at least `d` in the second group of steps, and at least `d'` in both groups. Then it is enough to
know the Markov bounds for the whole overlap, and the following ones for nested regions `N ⊆ N'` with levels
in `[-10, 20]` in one sector: the bound `ε₀` if the level gap is at least `d`, and the bound `ε₀'` if `N` has
no near sites and the level gap is at least `d'`. -/
theorem Sectors.MarkovTwo.of_gaps {v : SweepLevels (n₁ + n₂)} (h : g.Comparison Kp Km Kc η η₀ H₀ Λ)
    (h1 : 1 ≤ Λ₀) (h2 : Λ₀ ≤ Λ) (h3 : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (h4 : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀) (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ)
    (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁) (hQ : ∀ x ∈ Q, -1 ≤ g.lev x ∧ g.lev x ≤ 2) (hQD : Q ∩ Nr ⊆ D₀)
    (hd : d ≤ 1) (hd' : d' ≤ 1) (hv : ∀ k, n₁ ≤ k → k < n₁ + n₂ → v.StepGap k d)
    (hv' : ∀ k < n₁ + n₂, v.StepGap k d') (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hUV' : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀')
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap d N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀)
    (hM' : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → Disjoint N Nr → g.Gap d' N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀') :
    g.MarkovTwo v Kp Km Kc Nr D₀ Q (g.memory Q) η η₀ H₀ Λ Λ₀ Λ₁ ε₀ ε₀' := by
  have far : ∀ {i : 𝒥} {N N' : Finset W}, N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap d' N N' →
      bufferInfo (g.gibbs Km Kc) (N \ Nr) N' ≤ ε₀' := fun a b c =>
    hM' _ _ _ (sdiff_subset.trans a) b sdiff_disjoint (c.mono sdiff_subset)
  have hstep : ∀ (i : 𝒥) {k : ℕ}, k < n₁ + n₂ →
      g.block i (v.p₁ k) (v.q₀ k) ⊆ g.block i (v.p₀ k) (v.q₁ k) ∧
        g.block i (v.p₀ k) (v.q₁ k) ⊆ g.block i (-10) 20 := fun i k hk => by
    have h1 := v.left_le k hk
    have h2 := v.right_le k hk
    have h3 := v.neg_ten_le hk.le
    have h4 := (hv' k hk).high
    exact ⟨block_subset (by linarith) (by linarith), block_subset (by linarith) (by linarith)⟩
  have hdet : ∀ (i : 𝒥) {k j : ℕ}, k < n₁ + n₂ → j < 4 → g.detector v i k (j + 1) ⊆ g.block i (-10) 20 := by
    intro i k j hk hj
    have h1 := v.right_le k hk
    have h2 := v.ten_le (k := k + 1) hk
    have h3 := (hv' k hk).high
    have h4 : ((j + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hj
    have h5 : v.b (k + 1) ≤ v.lo k (j + 1) := by
      rw [SweepLevels.lo]
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (v.q₀ k - v.b (k + 1)) / 4 by linarith)
      linarith
    have h6 : v.hi k (j + 1) ≤ v.b k := by
      rw [SweepLevels.hi]
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (v.b k - v.q₁ k) / 4 by linarith)
      linarith
    exact rim_subset_block (by linarith) (by linarith)
  have hmem : ∀ (i : 𝒥) {j : ℕ}, j < 4 → g.memory Q i (j + 1) ⊆ g.block i (-10) 20 := by
    intro i j hj
    have h4 : (j : ℝ) + 1 ≤ 4 := by exact_mod_cast hj
    rw [Sectors.memory_succ]
    exact block_subset (by linarith) (by linarith)
  have hgap : ∀ {e : ℝ} {N N' : Finset W}, e ≤ 1 → g.Gap 1 N N' → g.Gap e N N' := fun he h x hx y hy hs =>
    he.trans (h x hx y hy hs)
  exact
  { h with
    near_one := h1
    near_size := h2
    near_dim := h3
    site_dim := h4
    sectors_one := h5
    sectors_size := h6
    sectors_le := h7
    markov_overlap := hUV
    markov_overlap_far := hUV'
    markov_copies := fun i => hM i _ _ (block_subset (by norm_num) (by norm_num))
      (block_subset (by norm_num) (by norm_num)) (Sectors.gap_block (by linarith) (by linarith))
    markov_copies_far := fun i => far (block_subset (by norm_num) (by norm_num))
      (block_subset (by norm_num) (by norm_num)) (Sectors.gap_block (by linarith) (by linarith))
    markov_full := fun i k hk hk' => hM i _ _ (hstep i hk').1 (hstep i hk').2
      (Sectors.gap_block (hv k hk hk').left (hv k hk hk').right)
    markov_far := fun i k hk => far (hstep i hk).1 (hstep i hk).2
      (Sectors.gap_block (hv' k hk).left (hv' k hk).right)
    chain_zero := g.memory_zero Q
    chain_four := g.memory_four Q
    chain_sub := fun i j _ => (Sectors.memory_gap hQ i j).1
    near_sub := hQD
    markov_privacy := fun i j hj => hM i _ _ (Sectors.memory_gap hQ i j).1 (hmem i hj)
      (hgap hd (Sectors.memory_gap hQ i j).2)
    markov_privacy_far := fun i j hj => far (Sectors.memory_gap hQ i j).1 (hmem i hj)
      (hgap hd' (Sectors.memory_gap hQ i j).2)
    markov_detector := fun i k hk hk' j hj => hM i _ _ (g.detector_subset v i hk' j) (hdet i hk' hj)
      (Sectors.gap_rim ((hv k hk hk').lo_gap j) ((hv k hk hk').hi_gap j))
    markov_detector_far := fun i k _ hk' j hj => far (g.detector_subset v i hk' j) (hdet i hk' hj)
      (Sectors.gap_rim ((hv' k hk').lo_gap j) ((hv' k hk').hi_gap j))
    markov_detector_first := fun i k hk => by
      have hk' : k < n₁ + n₂ := by omega
      have h2 := v.right_le k hk'
      have h3 := v.ten_le (k := k + 1) hk'
      have h4 := (hv' k hk').high
      have h5 := v.lo_succ k 0
      have h6 := v.hi_succ k 0
      have h7 := (hv' k hk').lo_gap 0
      have h8 := (hv' k hk').hi_gap 0
      exact far (rim_subset (by linarith) (by linarith))
        (rim_subset_block (by linarith) (by linarith))
        (Sectors.gap_rim (by linarith) (by linarith)) }

/-- **The separation theorem with one scale and `n` equal steps, from level gaps.** This is
`pressure_le_of_markovOne'` for the levels of Sections 15.4 and 16.4. The Markov bound is assumed for the
whole overlap, and for all nested regions of one sector with levels in `[-10, 20]` and a level gap of at least
`2 / (3 n)`. -/
theorem pressure_le_of_gaps_uniform (h : g.Comparison Kp Km Kc η η₀ H₀ Λ)
    (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap (2 / (3 * n)) N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      1000 * Λ ^ 4 * (ε₀ ^ (1 / 8000 : ℝ) + 1 / 2 ^ n + 1 / √H₀) ≤
        pressure (place g.A Kp + place g.C Kc) :=
  pressure_le_of_markovOne' (.of_gaps h (two_div_three_mul_le n)
    (fun _ hk => SweepLevels.stepGap_uniform hk) hUV hM)

/-- **The separation theorem with two scales and the two groups of steps of Section 14.6, from level gaps.**
This is `pressure_le_of_markovTwo'` for the levels `SweepLevels.twoGroups n₁ n₂` and the memories of Section
14.4. The Markov bounds are assumed for the whole overlap, and for all nested regions `N ⊆ N'` of one sector
with levels in `[-10, 20]`, in two cases. If the level gap is at least `1 / (3 n₂)`, then the bound is `ε₀`.
If `N` has no near sites and the level gap is at least the smaller one of `1 / (3 n₁)` and `1 / (3 n₂)`, then
the bound is `ε₀'`. -/
theorem pressure_le_of_gaps_twoGroups (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) (h1 : 1 ≤ Λ₀) (h2 : Λ₀ ≤ Λ)
    (h3 : ∑ x ∈ Nr, Real.log (Fintype.card (S x)) ≤ Λ₀) (h4 : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ₀)
    (h5 : 1 ≤ Λ₁) (h6 : Λ₁ ≤ Λ) (h7 : (Fintype.card 𝒥 : ℝ) ≤ Λ₁)
    (hUV : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀)
    (hUV' : bufferInfo (g.gibbs Km Kc) (g.V \ Nr) g.C ≤ ε₀')
    (hM : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → g.Gap (1 / (3 * n₂)) N N' →
      bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀)
    (hM' : ∀ (i : 𝒥) (N N' : Finset W), N ⊆ N' → N' ⊆ g.block i (-10) 20 → Disjoint N Nr →
      g.Gap (min (1 / (3 * n₁)) (1 / (3 * n₂))) N N' → bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀')
    (hMC : M ⊆ g.C) (hC₁ : C₁ ⊆ g.C) (hJQ : g.A ∩ g.C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (hQD : Q ∩ Nr ⊆ D₀) (hQ : ∀ x ∈ Q, g.lev x ≤ 2) {KM : Matrix (Reg.Part S M) (Reg.Part S M) ℂ}
    {K' : Matrix (Reg.Part S C₁) (Reg.Part S C₁) ℂ}
    (hs : StripSplit hMC hC₁ (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      8000 * (η' + Λ₁ * ((Λ / 2 ^ n₁ + Λ₀) / 2 ^ n₂) +
        Λ₁ * Λ₀ ^ 4 * (1 + Real.log Λ) * ε₀ ^ (1 / 112000 : ℝ) +
        Λ ^ 5 * (ε₀' ^ (1 / 112000 : ℝ) + 1 / √H₀)) ≤ pressure (place g.A Kp + place g.C Kc) :=
  pressure_le_of_markovTwo' (.of_gaps (v := SweepLevels.twoGroups n₁ n₂) h h1 h2 h3 h4 h5 h6 h7
      (fun x hx => ⟨Sectors.mem_C.mp (hMC (hQM hx)), hQ x hx⟩) hQD (one_div_three_mul_le n₂)
      ((min_le_right _ _).trans (one_div_three_mul_le n₂))
      (fun _ hk _ => SweepLevels.stepGap_twoGroups_second n₂ hk)
      (fun k _ => SweepLevels.stepGap_twoGroups n₁ n₂ k) hUV hUV' hM hM')
    hMC hC₁ hJQ hQM hDQ (fun x hx => (hQ x hx).trans (by norm_num)) hs

end Gaps

end GibbsDepth
