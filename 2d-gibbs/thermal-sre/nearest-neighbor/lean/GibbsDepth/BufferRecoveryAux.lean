import GibbsDepth.LineLists
import GibbsDepth.OrdinaryReferenceAux
import GibbsDepth.PairedInformation
import GibbsDepth.SeamAmplitude

/-!
# Auxiliary results for the recovery across a wide buffer (Section 12.4)

The matrix part and the analytic part of `BufferRecovery.lean`. The geometry is in that file.

**From commutators to an isometry.** For a memory `Q` an operator `M` on all registers is regarded as the
map `memo Q M` from the memory to the memory and the emission. The emission is the complement of `Q` with its
copy. The isometry (204) of a faithful density `τ` is `memo Q (emissionOp Q τ)`, where `emissionOp Q τ` is
`√τ τ_Q^{-1/2}`.
* `exists_isometry_of_comm`: if an isometry nearly intertwines the unitaries on `A`, it is close to an
  isometry that acts identically on `A`. One takes the average over the unitaries and then its polar
  isometry. The error increases by a factor two.
* `petz_adj_eq`, `norm_memo_comm_eq`: the relation to the Kraus matrices of `OrdinaryReferenceAux.lean`,
  Eq. (279).
* `CutForm`: an amplitude `M = U (S_L ⊗ S_R) G` with exact roots on both sides, Eq. (278).
  `CutForm.comm_le`: its isometry nearly intertwines the unitaries on `A`. This is Lemma 18 for `M` and for
  the row `[K_j M]_j`, Eqs. (280) and (281).

**The Gibbs state and the pressure.**
* `trNorm_gibbs_sub_le`, `stationary_le`, `cmi_le_of_stationary`: Eq. (277) from Eq. (276) and the isometry.
* `recovered`, `norm_heisenberg_le`, `freeEnt_recovered_ge`, `compatiblePressure_of_recovery`: the proof of
  Corollary 2, Eqs. (283) and (284), for matrices.

**The amplitude of a line.**
* `cutPatch`: the flow that restores the ordinary terms along a line, with the exact Gibbs root of all other
  terms at the start. The large terms are arbitrary.
* `LineData`: the hypotheses of Lemma 17 for the anchors on the line and for the protected end `A`.
  `LineData.errors`: the regular form (249). `LineData.cutForm`: the amplitude has the form (278).
* `exists_recovery_of_line`: the density `τ = M M† / Tr M M†` satisfies the log bound (276), and its isometry
  is close to an isometry that acts identically on `A`. The error of the isometry is `exp (-(r + 2) s^{1/3})`,
  since the time in Lemma 18 is `(r + 4) s^{1/3}`.
-/

noncomputable section
open Matrix hiding row
open Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

section Types
variable {W : Type} [Fintype W] [DecidableEq W]

/-- The configurations of the emission for the memory `Q`: the complement of `Q` and its copy. -/
abbrev Emitted (q : ℕ) (Q : Finset W) : Type :=
  Reg.Part (fun _ : W => Fin q) Qᶜ × Reg.Part (fun _ : W => Fin q) Qᶜ

/-- The maps from the registers in `S` to the same registers and the emission for the memory `Q`. For `S ⊆ Q`
such a map is extended by the identity to the other registers of the memory, see `Reg.idOn`. -/
abbrev EmissionMap (q : ℕ) (Q S : Finset W) : Type :=
  Matrix (Reg.Part (fun _ : W => Fin q) S × Emitted q Q) (Reg.Part (fun _ : W => Fin q) S) ℂ

end Types

namespace CoreHam

section Part
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} (P : CoreHam L q r₀ b B)

/-- A part of the terms: the ordinary terms in `F'` and the large terms with the property `I`. The other large
terms are replaced by zero, so the cores are the same. -/
def part (F' : Finset (Finset (Site L))) (I : B → Prop) [DecidablePred I] : CoreHam L q r₀ b B where
  H := P.H
  F := F'
  core := P.core
  big i := if I i then P.big i else 0
  herm i := by split_ifs; exacts [P.herm i, isHermitian_zero]
  supp i := by split_ifs; exacts [P.supp i, supportedOn_zero _]

variable [Fintype B] {P} {F' : Finset (Finset (Site L))} {I : B → Prop} [DecidablePred I]
  {S₀ E : Finset (Site L)} {l₀ : ℕ} {C₀ T : ℝ}

theorem IsCut.part (h : P.IsCut C₀ T S₀ l₀ E) (hF : F' ⊆ P.F) : (P.part F' I).IsCut C₀ T S₀ l₀ E := by
  obtain ⟨τ, k, g, hw, hk⟩ := h
  refine ⟨τ, k, g, ⟨hw.nonneg, hw.start, hw.core, fun Z hZ => hw.term Z (hF hZ), fun j hj => ?_,
    hw.contains⟩, hk⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hF) fun _ _ _ => norm_nonneg _).trans
    (hw.wall j hj)

theorem part_total (F' : Finset (Finset (Site L))) (I : B → Prop) [DecidablePred I] :
    (P.part F' I).total = ∑ Z ∈ F', P.H.term Z + ∑ i with I i, P.big i := by
  rw [total, sum_filter]; rfl

/-- The total strength of the terms. -/
def normSum : ℝ := ∑ Z ∈ P.F, ‖P.H.term Z‖ + ∑ i, ‖P.big i‖

theorem norm_part_le (hF : F' ⊆ P.F) : ‖(P.part F' I).total‖ ≤ P.normSum := by
  rw [part_total, normSum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => norm_nonneg _)) ((norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _)))

end Part

end CoreHam

namespace BufferRecovery
open Reg OrdinaryReference PolarLog LinkedOperations GibbsMarkov FieldsToPressure
open Schedule LineLists OrientedBase

/-! ### The polar isometry -/

section Polar
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **The polar isometry.** A matrix with singular values in `[1 - ε, 1 + ε]` has distance at most `ε` from
an isometry. -/
theorem exists_polar_isometry {V : Matrix m n ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h1 : ((((1 - ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ≤ Vᴴ * V)
    (h2 : Vᴴ * V ≤ (((1 + ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) :
    ∃ D : Matrix n n ℂ, (V * D)ᴴ * (V * D) = 1 ∧ ‖V * D - V‖ ≤ ε := by
  have hG : (Vᴴ * V).IsHermitian := isHermitian_conjTranspose_mul_self V
  have he : ∀ i, (1 - ε) ^ 2 ≤ hG.eigenvalues i ∧ hG.eigenvalues i ≤ (1 + ε) ^ 2 := fun i => by
    have k1 := quad_nonneg (Matrix.le_iff.mp h1) (eigvec hG i)
    have k2 := quad_nonneg (Matrix.le_iff.mp h2) (eigvec hG i)
    rw [quad_sub, quad_real_smul, quad_one, vnorm_eigvec, quad_eigvec] at k1 k2
    constructor <;> linarith
  have hs : ∀ i, 1 - ε ≤ √(hG.eigenvalues i) ∧ √(hG.eigenvalues i) ≤ 1 + ε := fun i =>
    ⟨Real.le_sqrt_of_sq_le (he i).1, Real.sqrt_le_iff.mpr ⟨by linarith, (he i).2⟩⟩
  have hpos : ∀ i, 0 < hG.eigenvalues i := fun i => (pow_pos (by linarith) 2).trans_le (he i).1
  set D := hermFn hG fun x => (√x)⁻¹ with hD
  have hDh : Dᴴ = D := (hermFn_isHermitian hG _).eq
  have hGe : Vᴴ * V = hermFn hG id := (hermFn_eq_spectral hG).symm
  have e1 : (V * D)ᴴ * (V * D) = D * (Vᴴ * V) * D := by
    rw [conjTranspose_mul, hDh]; simp only [Matrix.mul_assoc]
  have e2 : (V * D - V)ᴴ * (V * D - V) = hermFn hG fun x => ((√x)⁻¹ - 1) * x * ((√x)⁻¹ - 1) := by
    have h3 : V * D - V = V * hermFn hG fun x => (√x)⁻¹ - 1 := by
      rw [hermFn_sub hG (fun x => (√x)⁻¹) (fun _ => 1), hermFn_one, Matrix.mul_sub, Matrix.mul_one]
    rw [h3, conjTranspose_mul, (hermFn_isHermitian hG _).eq]
    calc _ = (hermFn hG fun x => (√x)⁻¹ - 1) * (Vᴴ * V) * hermFn hG fun x => (√x)⁻¹ - 1 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          nth_rewrite 2 [hGe]
          rw [hermFn_mul, hermFn_mul]; rfl
  refine ⟨D, ?_, ?_⟩
  · rw [e1]
    nth_rewrite 1 [hGe]
    rw [hD, hermFn_mul, hermFn_mul]
    refine hermFn_eq_one_of_forall hG fun i => ?_
    have h3 := Real.mul_self_sqrt (hpos i).le
    have h4 : √(hG.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
    simp only [id]
    nth_rewrite 2 [← h3]
    field_simp
  · have h3 : ‖V * D - V‖ * ‖V * D - V‖ ≤ ε * ε := by
      rw [← l2_opNorm_conjTranspose_mul_self, e2]
      refine norm_hermFn_le hG (by positivity) fun i => ?_
      have h3 := Real.mul_self_sqrt (hpos i).le
      have h4 : √(hG.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
      set y := √(hG.eigenvalues i)
      have h5 : (y⁻¹ - 1) * hG.eigenvalues i * (y⁻¹ - 1) = (1 - y) * (1 - y) := by
        rw [← h3]; field_simp
      rw [h5, abs_mul_self]
      have h6 := hs i
      nlinarith
    exact abs_le_of_sq_le_sq' (by nlinarith) hε |>.2
end Polar

/-! ### Operators from the memory to the memory and the emission -/

section Memory
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {A Q : Finset W}

/-- The operator `M` on all registers, as an operator from the copy of the memory `Q` to the memory and the
emission. The isometry (204) has this form. -/
def memo (Q : Finset W) (M : Op W q) :
    EmissionMap q Q Q :=
  memoryForm (splitAt (R := fun _ : W => Fin q) Q M)

theorem memo_sub (M N : Op W q) : memo Q (M - N) = memo Q M - memo Q N := rfl

theorem memo_smul (c : ℂ) (M : Op W q) : memo Q (c • M) = c • memo Q M := rfl

theorem memo_sum {κ : Type*} (s : Finset κ) (f : κ → Op W q) :
    memo Q (∑ i ∈ s, f i) = ∑ i ∈ s, memo Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]; rfl

/-- The gram matrix. -/
theorem memo_gram (M : Op W q) : (memo Q M)ᴴ * memo Q M = marg (R := fun _ : W => Fin q) Q (Mᴴ * M) := by
  rw [memo, memoryForm_gram, ← matPtrace2_splitAt]
  congr 1
  rw [splitAt, splitAt, conjTranspose_submatrix, submatrix_mul_equiv]

theorem norm_memo_sq (M : Op W q) :
    ‖memo Q M‖ * ‖memo Q M‖ = ‖marg (R := fun _ : W => Fin q) Q (Mᴴ * M)‖ := by
  rw [← l2_opNorm_conjTranspose_mul_self, memo_gram]

variable [NeZero q]

/-- The norm as the norm of a row, with the Weyl operators as Kraus matrices of the partial trace. -/
theorem norm_memo_eq (M : Op W q) : ‖memo Q M‖ =
    √((q : ℝ) ^ #Qᶜ) * ‖row fun w : (Qᶜ : Finset W) → Fin q × Fin q => weylKr Qᶜ w * Mᴴ‖ := by
  have hq : (0 : ℝ) < (q : ℝ) ^ #Qᶜ := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have h1 := norm_row_sq fun w : (Qᶜ : Finset W) → Fin q × Fin q => weylKr Qᶜ w * Mᴴ
  have h2 : ∑ w : (Qᶜ : Finset W) → Fin q × Fin q, weylKr Qᶜ w * Mᴴ * (weylKr Qᶜ w * Mᴴ)ᴴ =
      ((q : ℂ) ^ #Qᶜ)⁻¹ • place (R := fun _ : W => Fin q) Q (marg (R := fun _ : W => Fin q) Q (Mᴴ * M)) := by
    have h3 := spread_marg Q (Mᴴ * M)
    rw [GibbsMarkov.spread, GibbsMarkov.card_word, Nat.cast_pow] at h3
    rw [h3, ← sum_weylKr]
    refine sum_congr rfl fun w _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [h2, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, norm_place, ← norm_memo_sq] at h1
  set r := ‖row fun w : (Qᶜ : Finset W) → Fin q × Fin q => weylKr Qᶜ w * Mᴴ‖
  have h4 : ‖memo Q M‖ * ‖memo Q M‖ = (√((q : ℝ) ^ #Qᶜ) * r) * (√((q : ℝ) ^ #Qᶜ) * r) := by
    calc _ = (q : ℝ) ^ #Qᶜ * (r * r) := by rw [h1, mul_inv_cancel_left₀ hq.ne']
      _ = (√((q : ℝ) ^ #Qᶜ) * √((q : ℝ) ^ #Qᶜ)) * (r * r) := by rw [Real.mul_self_sqrt hq.le]
      _ = _ := by ring
  exact (mul_self_inj (norm_nonneg _) (by positivity)).mp h4

/-- **From the unitaries on `A` to the partial trace over `A`.** -/
theorem norm_memo_sub_expect_le (hA : A ⊆ Q) {M : Op W q} {ε : ℝ}
    (h : ∀ U ∈ unitary (Op W q), SupportedOn A U → ‖memo Q (M * U - U * M)‖ ≤ ε) :
    ‖memo Q (M - expect A M)‖ ≤ ε := by
  have hq : (q : ℂ) ^ (2 * #A) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hcard : Fintype.card (A → Fin q × Fin q) = q ^ (2 * #A) := by simp [pow_mul, sq]
  have e : memo Q (M - expect A M) = ((q : ℂ) ^ (2 * #A))⁻¹ •
      ∑ w : A → Fin q × Fin q, memo Q ((M * weyl w - weyl w * M) * (weyl w)ᴴ) := by
    have e1 : ∀ w : A → Fin q × Fin q, (M * weyl w - weyl w * M) * (weyl w)ᴴ =
        M - weyl w * M * (weyl w)ᴴ := fun w => by
      rw [Matrix.sub_mul, Matrix.mul_assoc M, unitary_mul_adj (weyl_mem_unitary w), Matrix.mul_one]
    have e2 : M - expect A M = ((q : ℂ) ^ (2 * #A))⁻¹ •
        ∑ w : A → Fin q × Fin q, (M - weyl w * M * (weyl w)ᴴ) := by
      rw [sum_sub_distrib, smul_sub, average_weyl, sum_const, card_univ, hcard,
        ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, inv_smul_smul₀ hq]
    simp only [e1]
    rw [← memo_sum, ← memo_smul, ← e2]
  rw [e]
  refine norm_average_le' A fun w => ?_
  have hw := weyl_mem_unitary w
  have h1 : SupportedOn Q (weyl w)ᴴ := ((supportedOn_weyl w).mono hA).conjTranspose
  have h2 : memo Q ((M * weyl w - weyl w * M) * (weyl w)ᴴ) =
      memo Q (M * weyl w - weyl w * M) * restrict Q (weyl w)ᴴ := by
    have h3 := memoryForm_place_mul (R := fun _ : W => Fin q) (Q := Q) (M * weyl w - weyl w * M)
      (restrict Q (weyl w)ᴴ)
    rw [place_restrict h1] at h3
    exact h3
  rw [h2]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    (h _ hw (supportedOn_weyl w)))
  rw [norm_restrict h1]
  exact norm_adj_unitary_le hw

omit [NeZero q] in
/-- An operator that does not touch `A` acts identically on `A`. -/
theorem exists_memo_eq_idOn (hA : A ⊆ Q) {M : Op W q} (hM : SupportedOn Aᶜ M) :
    ∃ V : EmissionMap q Q (Q \ A), memo Q M = idOn sdiff_subset V := by
  have hd : Disjoint (Q \ A) Qᶜ := disjoint_compl_right.mono_left sdiff_subset
  have e : Aᶜ = Q \ A ∪ Qᶜ := by
    ext x
    simp only [mem_compl, mem_union, mem_sdiff]
    have := @hA x
    tauto
  rw [e] at hM
  have h := memoryForm_place (R := fun _ : W => Fin q) (sdiff_subset : Q \ A ⊆ Q) hd (restrict (Q \ A ∪ Qᶜ) M)
  rw [place_restrict hM] at h
  exact ⟨_, h⟩
end Memory

section IdOn
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, DecidableEq (R i)] {Q S : Finset ι} {E : Type*}

theorem idOn_sub (h : S ⊆ Q) (V V' : Matrix (Part R S × E) (Part R S) ℂ) :
    idOn h (V - V') = idOn h V - idOn h V' := by
  ext p q
  simp only [idOn, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

variable [∀ i, Fintype (R i)] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem norm_idOn_le (h : S ⊆ Q) (V : Matrix (Part R S × E) (Part R S) ℂ) : ‖idOn h V‖ ≤ ‖V‖ := by
  have h1 : ‖idOn h V‖ * ‖idOn h V‖ ≤ ‖V‖ * ‖V‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, idOn_gram, ← l2_opNorm_conjTranspose_mul_self]
    exact norm_starAlgHom_le _ _
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h1

/-- An operator on some registers is positive if it is positive on more registers. -/
theorem posSemidef_of_placeSub (h : S ⊆ Q) [Nonempty (Part R (Q \ S))] {T : Matrix (Part R S) (Part R S) ℂ}
    (hT : (placeSub h T).PosSemidef) : T.PosSemidef := by
  obtain ⟨t⟩ := ‹Nonempty (Part R (Q \ S))›
  have h1 := hT.submatrix fun s : Part R S => join disjoint_sdiff (union_sdiff_of_subset h) (s, t)
  convert h1 using 1
  ext s s'
  rw [submatrix_apply, placeSub_join, if_pos rfl]

/-- **The localized isometry.** Let the isometry `J` be close to an operator that acts identically on the
registers outside of `S`. Then it is close to an isometry of this kind. The error increases by a factor
two. -/
theorem exists_idOn_isometry (h : S ⊆ Q) [Nonempty (Part R (Q \ S))] {J : Matrix (Part R Q × E) (Part R Q) ℂ}
    (hJ : Jᴴ * J = 1) {V : Matrix (Part R S × E) (Part R S) ℂ} {ε : ℝ} (hε1 : ε < 1)
    (hV : ‖J - idOn h V‖ ≤ ε) :
    ∃ V' : Matrix (Part R S × E) (Part R S) ℂ, V'ᴴ * V' = 1 ∧ ‖J - idOn h V'‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hV
  have hv : ∀ v, (1 - ε) * vnorm v ≤ vnorm (idOn h V *ᵥ v) ∧ vnorm (idOn h V *ᵥ v) ≤ (1 + ε) * vnorm v := by
    intro v
    have h1 : vnorm (J *ᵥ v) = vnorm v := by
      have h2 := quad_gram J v
      rw [hJ, quad_one] at h2
      exact ((sq_eq_sq₀ (vnorm_nonneg _) (vnorm_nonneg _)).mp h2).symm
    have h2 := abs_le.mp (abs_vnorm_sub_vnorm_le (J *ᵥ v) (idOn h V *ᵥ v))
    rw [← sub_mulVec, h1] at h2
    have h3 := (vnorm_mulVec_le (J - idOn h V) v).trans (mul_le_mul_of_nonneg_right hV (vnorm_nonneg v))
    constructor <;> linarith [h2.1, h2.2]
  have hh : (Vᴴ * V).IsHermitian := isHermitian_conjTranspose_mul_self V
  have k1 : (((1 - ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Part R S) (Part R S) ℂ) ≤ Vᴴ * V := by
    refine Matrix.le_iff.mpr (posSemidef_of_placeSub h ?_)
    rw [map_sub, map_smul, map_one, ← idOn_gram]
    refine posSemidef_of_quad ((isHermitian_conjTranspose_mul_self _).sub (isHermitian_real_smul_one _))
      fun v => ?_
    rw [quad_sub, quad_gram, quad_real_smul, quad_one]
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (vnorm_nonneg v)) (hv v).1 2
    rw [mul_pow] at h1
    linarith
  have k2 : Vᴴ * V ≤ (((1 + ε) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Part R S) (Part R S) ℂ) := by
    refine Matrix.le_iff.mpr (posSemidef_of_placeSub h ?_)
    rw [map_sub, map_smul, map_one, ← idOn_gram]
    refine posSemidef_of_quad ((isHermitian_real_smul_one _).sub (isHermitian_conjTranspose_mul_self _))
      fun v => ?_
    rw [quad_sub, quad_gram, quad_real_smul, quad_one]
    have h1 := pow_le_pow_left₀ (vnorm_nonneg _) (hv v).2 2
    rw [mul_pow] at h1
    linarith
  obtain ⟨D, h1, h2⟩ := exists_polar_isometry hε hε1 k1 k2
  refine ⟨V * D, h1, ?_⟩
  have h3 : J - idOn h (V * D) = (J - idOn h V) + idOn h (V - V * D) := by rw [idOn_sub]; abel
  rw [h3]
  have h4 : ‖V - V * D‖ ≤ ε := by rw [norm_sub_rev]; exact h2
  exact (norm_add_le _ _).trans ((add_le_add hV ((norm_idOn_le h _).trans h4)).trans (by linarith))

end IdOn

section Isometry
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A Q : Finset W}

/-- **From commutators to a localized isometry**, the last step in the proof of the first part of Lemma 19.
Suppose that the isometry given by `M` nearly intertwines all unitaries on `A`. Let `A'` be a set on which the
partial trace of `M` over `A` acts trivially, for instance `A' = A`. Then the isometry is close to an isometry
that acts identically on `A'`. -/
theorem exists_isometry_of_comm {A' : Finset W} (hA : A ⊆ Q) (hA' : A' ⊆ Q) {M : Op W q}
    (hM : (memo Q M)ᴴ * memo Q M = 1) (hs : SupportedOn A'ᶜ (expect A M)) {ε : ℝ} (hε : ε < 1)
    (h : ∀ U ∈ unitary (Op W q), SupportedOn A U → ‖memo Q (M * U - U * M)‖ ≤ ε) :
    ∃ V : EmissionMap q Q (Q \ A'), Vᴴ * V = 1 ∧
        ‖memo Q M - idOn sdiff_subset V‖ ≤ 2 * ε := by
  haveI : Nonempty (Part (fun _ : W => Fin q) (Q \ (Q \ A'))) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := exists_memo_eq_idOn hA' hs
  have h1 := norm_memo_sub_expect_le hA h
  rw [memo_sub, hV] at h1
  have h2 := exists_idOn_isometry (R := fun _ : W => Fin q) (E := Emitted q Q) (sdiff_subset : Q \ A' ⊆ Q)
    (J := memo Q M) (V := V) (ε := ε)
  exact h2 hM hε h1

theorem posDef_marg (Q : Finset W) {τ : Op W q} (hτ : τ.PosDef) :
    (marg (R := fun _ : W => Fin q) Q τ).PosDef := by
  haveI : Nonempty (Part (fun _ : W => Fin q) Qᶜ) := ⟨fun _ => 0⟩
  have e : marg (R := fun _ : W => Fin q) Q τ =
      matPtrace2 (matReindex (glue (R := fun _ : W => Fin q) Q) τ) := by
    ext x x'
    rfl
  rw [e]
  exact posDef_matPtrace2 (matReindex_posDef _ hτ)

/-- The operator that gives the isometry (204) of a faithful density. -/
def emissionOp (Q : Finset W) (τ : Op W q) : Op W q :=
  rootOf τ * place (R := fun _ : W => Fin q) Q (invRootOf (marg (R := fun _ : W => Fin q) Q τ))

/-- The isometry (204) of a faithful density. -/
theorem emission_eq_memo {τ : Op W q} (hτ : τ.PosDef) (Q : Finset W) (w : Part (fun _ : W => Fin q) Qᶜ) :
    emission (splitAt (R := fun _ : W => Fin q) Q τ) w = memo Q (emissionOp Q τ) := by
  have h1 : (matPtrace2 (splitAt (R := fun _ : W => Fin q) Q τ)).PosDef := posDef_marg Q hτ
  have h2 := rootOf_splitAt (R := fun _ : W => Fin q) Q hτ.posSemidef
  rw [emission_of_posDef h1, h2]
  exact (memoryForm_place_mul (R := fun _ : W => Fin q) (Q := Q) (rootOf τ) _).symm
end Isometry

section Petz
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A Q : Finset W}

omit [NeZero q] in
theorem posSemidef_place (Q : Finset W) {X : Op Q q} (hX : X.PosSemidef) :
    (place (R := fun _ : W => Fin q) Q X).PosSemidef := by
  have h := congrArg (place (R := fun _ : W => Fin q) Q) (rootOf_mul_conjTranspose hX)
  rw [map_mul, place_conjTranspose] at h
  rw [← h]
  exact posSemidef_self_mul_conjTranspose _

theorem emission_op_isometry {τ : Op W q} (hτ : τ.PosDef) (Q : Finset W) :
    (memo Q (emissionOp Q τ))ᴴ * memo Q (emissionOp Q τ) = 1 := by
  have w : Part (fun _ : W => Fin q) Qᶜ := fun _ => 0
  have h1 := emission_isometry (σ := splitAt (R := fun _ : W => Fin q) Q τ)
    (hτ.posSemidef.submatrix (glue (R := fun _ : W => Fin q) Q)) w
  rwa [emission_eq_memo hτ Q w] at h1

/-- The Kraus matrices of the recovery channel in terms of the isometry (204). The recovery channel first
applies this isometry and then discards the copy of the complement, Eq. (279). -/
theorem petz_adj_eq {M S D τ : Op W q} {t : ℝ} (ht : 0 < t) (hτ : τ.PosDef) (hM : M * Mᴴ = (t : ℂ) • τ)
    (hS : S.PosDef) (hSS : S * S = M * Mᴴ) (hD : D.PosDef) (hDD : D * D = expect Qᶜ (M * Mᴴ))
    (w : (Qᶜ : Finset W) → Fin q × Fin q) :
    (petz (weylKr Qᶜ) M S D w)ᴴ = ((√((q : ℝ) ^ #Qᶜ) : ℝ) : ℂ) • (weylKr Qᶜ w * (emissionOp Q τ)ᴴ) := by
  have hq : (0 : ℝ) < (q : ℝ) ^ #Qᶜ := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  set c := (q : ℝ) ^ #Qᶜ with hc
  set ν := marg (R := fun _ : W => Fin q) Q τ with hν
  have hνp : ν.PosDef := posDef_marg Q hτ
  -- the root of the density
  have e1 : S = ((√t : ℝ) : ℂ) • rootOf τ := by
    refine posSemidef_sqrt_unique ((rootOf_posSemidef τ).smul (Complex.zero_le_real.mpr (Real.sqrt_nonneg t)))
      hS.posSemidef ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rootOf_mul_self hτ.posSemidef, hSS, hM,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  -- the root of its reduction
  have hr : (rootOf ν).PosDef := rootOf_posDef hνp
  have e2 : D = ((√(t / c) : ℝ) : ℂ) • place (R := fun _ : W => Fin q) Q (rootOf ν) := by
    refine posSemidef_sqrt_unique ((posSemidef_place Q (rootOf_posSemidef ν)).smul
      (Complex.zero_le_real.mpr (Real.sqrt_nonneg _))) hD.posSemidef ?_
    have h3 := spread_marg Q τ
    rw [GibbsMarkov.spread, GibbsMarkov.card_word, Nat.cast_pow] at h3
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, rootOf_mul_self hνp.posSemidef, hDD, hM,
      map_smul, ← h3, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos ht hq).le]
    congr 1
    rw [hc]; push_cast; rw [div_eq_mul_inv]
  have h4 : ((√(t / c) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos ht hq)).ne'
  have e3 : D⁻¹ = (((√(t / c))⁻¹ : ℝ) : ℂ) • place (R := fun _ : W => Fin q) Q (invRootOf ν) := by
    refine inv_eq_right_inv ?_
    rw [e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    have h5 : rootOf ν * invRootOf ν = 1 := by
      have := suppOf_of_posDef hνp
      rwa [suppOf] at this
    rw [h5, map_one, Complex.ofReal_inv, mul_inv_cancel₀ h4, one_smul]
  have h6 : (S⁻¹)ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, hS.1.eq]
  have h7 : Commute (place (R := fun _ : W => Fin q) Q (invRootOf ν)) (weylKr Qᶜ w) :=
    (supportedOn_place Q _).commute (supportedOn_weylKr w) disjoint_compl_right
  have h8 : (√(t / c))⁻¹ * √t = √c := by
    rw [Real.sqrt_div ht.le, inv_div, div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']
  rw [petz_adj, conjTranspose_mul, h6]
  calc D⁻¹ * (weylKr Qᶜ w * M) * (Mᴴ * S⁻¹) = D⁻¹ * weylKr Qᶜ w * (M * Mᴴ) * S⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = D⁻¹ * weylKr Qᶜ w * S := by
        rw [← hSS]
        calc _ = D⁻¹ * weylKr Qᶜ w * S * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [unit_mul_inv hS.isUnit, Matrix.mul_one]
    _ = ((√c : ℝ) : ℂ) • (place (R := fun _ : W => Fin q) Q (invRootOf ν) * weylKr Qᶜ w * rootOf τ) := by
        rw [e3, e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, h8]
    _ = _ := by
        rw [h7.eq, emissionOp, conjTranspose_mul, (rootOf_isHermitian τ).eq, ← place_conjTranspose,
          (invRootOf_isHermitian ν).eq, Matrix.mul_assoc]

/-- The commutators with the isometry (204) in terms of the Kraus matrices. -/
theorem norm_memo_comm_eq {M S D τ : Op W q} {t : ℝ} (ht : 0 < t) (hτ : τ.PosDef) (hM : M * Mᴴ = (t : ℂ) • τ)
    (hS : S.PosDef) (hSS : S * S = M * Mᴴ) (hD : D.PosDef) (hDD : D * D = expect Qᶜ (M * Mᴴ))
    {P : Op W q} (hP : SupportedOn Q P) :
    ‖memo Q (emissionOp Q τ * Pᴴ - Pᴴ * emissionOp Q τ)‖ =
      ‖row fun w : (Qᶜ : Finset W) → Fin q × Fin q =>
        P * (petz (weylKr Qᶜ) M S D w)ᴴ - (petz (weylKr Qᶜ) M S D w)ᴴ * P‖ := by
  have hq : (0 : ℝ) ≤ √((q : ℝ) ^ #Qᶜ) := Real.sqrt_nonneg _
  have e : (row fun w : (Qᶜ : Finset W) → Fin q × Fin q =>
      P * (petz (weylKr Qᶜ) M S D w)ᴴ - (petz (weylKr Qᶜ) M S D w)ᴴ * P) = ((√((q : ℝ) ^ #Qᶜ) : ℝ) : ℂ) •
        row fun w : (Qᶜ : Finset W) → Fin q × Fin q =>
          weylKr Qᶜ w * (emissionOp Q τ * Pᴴ - Pᴴ * emissionOp Q τ)ᴴ := by
    rw [← map_smul]
    congr 1
    funext w
    have h1 : Commute P (weylKr Qᶜ w) := hP.commute (supportedOn_weylKr w) disjoint_compl_right
    rw [Pi.smul_apply, petz_adj_eq ht hτ hM hS hSS hD hDD, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul Pᴴ, conjTranspose_conjTranspose,
      Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1.eq]
  rw [norm_memo_eq, e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]

end Petz

section CutForm
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A Q : Finset W}

/-- **The amplitude of a cut**, Eq. (278): `M = U (S_L ⊗ S_R) G`, where `S_L` and `S_R` are the exact Gibbs
roots of the two sides. The protected set `A` lies on the left side, and the complement of the memory `Q` on
the right side.
* The unitary `U` misses `A` and the complement of `Q`, and the right factor `G` misses `A`.
* `quiet`: the similarity by `G` hardly moves the evolution of the operators on `A`, Eq. (247). -/
structure CutForm (A Q : Finset W) (M U KL KR G Gi : Op W q) (Λ a δ T : ℝ) : Prop where
  factor : M = U * (gibbsRoot KL * gibbsRoot KR * G)
  unitary_U : U ∈ unitary (Op W q)
  herm_L : KL.IsHermitian
  herm_R : KR.IsHermitian
  inv : G * Gi = 1
  supp_U : SupportedOn (Q \ A) U
  supp_L : SupportedOn Q KL
  supp_R : SupportedOn Aᶜ KR
  supp_G : SupportedOn Aᶜ G
  comm : Commute KR KL
  norm_G : ‖G‖ ≤ Real.exp Λ
  norm_Gi : ‖Gi‖ ≤ Real.exp Λ
  norm_L : ‖KL‖ ≤ a
  norm_R : ‖KR‖ ≤ a
  quiet : ∀ P : Op W q, SupportedOn A P → ‖P‖ ≤ 1 → ∀ t, |t| ≤ T → ‖Gi * evo KL t P * G - evo KL t P‖ ≤ δ

/-- The bound of Lemma 18 for the amplitude and for the row of its partial matrix elements. -/
def cutErr (Λ δ T L₀ : ℝ) : ℝ := 2 * (polarConst * (2 * δ * L₀ + 2 * Λ / Real.cosh T + Real.exp (-T)))

variable {M U KL KR G Gi : Op W q} {Λ a δ T L₀ : ℝ}

omit [NeZero q] in
/-- The amplitude of a cut is invertible. -/
theorem CutForm.exists_inv (h : CutForm A Q M U KL KR G Gi Λ a δ T) : ∃ Mi : Op W q, M * Mi = 1 := by
  refine ⟨Gi * (gibbsRoot KR)⁻¹ * (gibbsRoot KL)⁻¹ * Uᴴ, ?_⟩
  calc _ = U * gibbsRoot KL * gibbsRoot KR * (G * Gi) * (gibbsRoot KR)⁻¹ * (gibbsRoot KL)⁻¹ * Uᴴ := by
        rw [h.factor]; simp only [Matrix.mul_assoc]
    _ = U * gibbsRoot KL * (gibbsRoot KR * (gibbsRoot KR)⁻¹) * (gibbsRoot KL)⁻¹ * Uᴴ := by
        rw [h.inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (gibbsRoot KL * (gibbsRoot KL)⁻¹) * Uᴴ := by
        rw [unit_mul_inv (isUnit_gibbsRoot KR), Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [unit_mul_inv (isUnit_gibbsRoot KL), Matrix.mul_one, unitary_mul_adj h.unitary_U]

/-- **Intertwining with the unitaries on `A`**, the main step in the proof of Lemma 19. -/
theorem CutForm.comm_le (h : CutForm A Q M U KL KR G Gi Λ a δ T) (hAQ : A ⊆ Q) (hT : 1 ≤ T) (hΛ : 0 ≤ Λ)
    (hΛT : 4 * Λ ≤ Real.cosh T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L₀)
    (hL' : 4 * Real.exp (2 * Λ) * (2 * a) ≤ 2 * δ * Real.exp L₀) {τ : Op W q} (hτp : τ.PosDef)
    (hτ : τ = (((M * Mᴴ).trace.re⁻¹ : ℝ) : ℂ) • (M * Mᴴ)) {P : Op W q} (hP : P ∈ unitary (Op W q))
    (sP : SupportedOn A P) :
    ‖memo Q (emissionOp Q τ * P - P * emissionOp Q τ)‖ ≤ cutErr Λ δ T L₀ := by
  have hR1 := isUnit_gibbsRoot KR
  have ha : 0 ≤ a := (norm_nonneg _).trans h.norm_L
  obtain ⟨Mi, hMi⟩ := h.exists_inv
  obtain ⟨S, hS, -, eS, -⟩ := exists_root (Nf := fun _ : Unit => (1 : Op W q)) (by simp) hMi
  obtain ⟨D, hD, -, eD, -⟩ := exists_root (sum_weylKr_one (q := q) Qᶜ) hMi
  have hSS : S * S = M * Mᴴ := by rw [eS]; simp
  have hDD : D * D = expect Qᶜ (M * Mᴴ) := by rw [eD, sum_weylKr]
  have ht : 0 < (M * Mᴴ).trace.re := (trace_gram_pos hMi).1
  have hMt : M * Mᴴ = (((M * Mᴴ).trace.re : ℝ) : ℂ) • τ := by
    rw [hτ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
  have hP' : Pᴴ ∈ unitary (Op W q) := unitary_adj hP
  have sP' : SupportedOn A Pᴴ := sP.conjTranspose
  have k0 := norm_memo_comm_eq ht hτp hMt hS hSS hD hDD (sP'.mono hAQ)
  rw [conjTranspose_conjTranspose] at k0
  rw [k0]
  refine (norm_petz_comm_le hS hSS hD (by rw [hDD, sum_weylKr]) Pᴴ).trans ?_
  rw [conjTranspose_conjTranspose]
  -- the common hypotheses
  have hA : M = U * (gibbsRoot KL * gibbsRoot KR * G) * (1 + (0 : Op W q)) := by
    rw [add_zero, Matrix.mul_one]; exact h.factor
  have n0 : ‖(0 : Op W q)‖ ≤ 1 / 2 := by rw [norm_zero]; norm_num
  obtain ⟨r1, r2⟩ := norm_gibbsRoot_le h.herm_R
  have r3 : Real.exp (‖KR‖ / 2) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith [h.norm_R])
  have cRL : Commute (gibbsRoot KR) KL := (commute_ex h.comm.symm _).symm
  have hd1 : Disjoint A (Q \ A) := disjoint_sdiff
  have cU : ∀ {X : Op W q}, SupportedOn A X → ‖X * U - U * X‖ = 0 := fun {X} hX => by
    rw [(hX.commute h.supp_U hd1).eq, sub_self, norm_zero]
  have hL'' : 4 * Real.exp (2 * Λ) * (‖KL‖ + 2 * (a / 2)) ≤ 2 * δ * Real.exp L₀ :=
    (mul_le_mul_of_nonneg_left (by linarith [h.norm_L]) (by positivity)).trans hL'
  have hloc : ∀ {X : Op W q}, X ∈ unitary (Op W q) → SupportedOn A X → ∀ t, |t| ≤ T →
      ‖Gi * evo KL t X * G - evo KL t X‖ ≤ 2 * δ / 2 := fun {X} hX hs t ht' =>
    (h.quiet X hs (norm_unitary_le hX) t ht').trans (by linarith)
  -- the row
  have k1 := one_site (Nf := weylKr (q := q) Qᶜ) (D := D) (P := Pᴴ) (δ := 2 * δ) (T := T) (Λ := Λ) (L₀ := L₀)
    (sum_weylKr_one Qᶜ) h.herm_L h.unitary_U h.inv hR1 hA hD eD
    (fun w => (supportedOn_weylKr w).commute (h.supp_U.mono sdiff_subset) disjoint_compl_left)
    (fun w => (supportedOn_weylKr w).commute h.supp_L disjoint_compl_left) cRL hP'
    (fun w => (sP'.mono hAQ).commute (supportedOn_weylKr w) disjoint_compl_right)
    (sP'.commute ((h.supp_R.smul _).exp : SupportedOn Aᶜ (gibbsRoot KR)) disjoint_compl_right)
    (sP'.commute h.supp_G disjoint_compl_right) n0 hT hΛ hΛT (by linarith) (by linarith) h.norm_G h.norm_Gi
    (by linarith : 0 ≤ a / 2) (r1.trans r3) (r2.trans r3) (hloc hP' sP')
    (by rw [conjTranspose_conjTranspose]; exact hloc hP sP) hL hL''
  -- the amplitude itself
  have k2 := one_site (Nf := fun _ : Unit => (1 : Op W q)) (D := S) (P := P) (δ := 2 * δ) (T := T) (Λ := Λ)
    (L₀ := L₀) (by simp) h.herm_L h.unitary_U h.inv hR1 hA hS eS (fun _ => Commute.one_left _)
    (fun _ => Commute.one_left _) cRL hP (fun _ => Commute.one_right _)
    (sP.commute ((h.supp_R.smul _).exp : SupportedOn Aᶜ (gibbsRoot KR)) disjoint_compl_right)
    (sP.commute h.supp_G disjoint_compl_right) n0 hT hΛ hΛT (by linarith) (by linarith) h.norm_G h.norm_Gi
    (by linarith : 0 ≤ a / 2) (r1.trans r3) (r2.trans r3) (hloc hP sP) (hloc hP' sP') hL hL''
  rw [cU sP', norm_zero, zero_mul, mul_zero, add_zero, zero_add] at k1
  rw [cU sP, norm_zero, zero_mul, mul_zero, add_zero, zero_add] at k2
  have k3 := (norm_le_norm_row (fun _ : Unit => P * (S⁻¹ * ((1 : Op W q) * M)) -
    S⁻¹ * ((1 : Op W q) * M) * P) ()).trans k2
  simp only [Matrix.one_mul] at k3
  rw [cutErr]
  linarith

end CutForm

section Distance
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace distance from the reference to the Gibbs state, by Pinsker's inequality. -/
theorem trNorm_gibbs_sub_le [Nonempty n] {K τ : Matrix n n ℂ} (hK : K.IsHermitian) (hτ : τ.PosDef)
    (htr : τ.trace = 1) {ε : ℝ} (h : ‖hermFn hτ.1 Real.log + K + (Reg.pressure K : ℂ) • 1‖ ≤ ε) :
    trNorm (gibbsState K - τ) ≤ √(2 * ε) := by
  have hσ := isDensity_gibbsState hK
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  have h1 := pinsker_test hσ hτ htr (norm_unitary_le hU)
  have h2 := ent_gibbsState_sub hK
  set σ := gibbsState K
  set Δ := hermFn hτ.1 Real.log + K + (Reg.pressure K : ℂ) • 1 with hΔ
  have h3 : (σ * hermFn hτ.1 Real.log).trace.re = (Δ * σ).trace.re - (K * σ).trace.re - Reg.pressure K := by
    have h4 : hermFn hτ.1 Real.log = Δ - K - (Reg.pressure K : ℂ) • 1 := by rw [hΔ]; abel
    rw [trace_mul_comm, h4, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Matrix.smul_mul,
      Matrix.one_mul, trace_smul, hσ.tr, smul_eq_mul, mul_one, Complex.sub_re, Complex.sub_re,
      Complex.ofReal_re]
  have h5 := (Complex.abs_re_le_norm _).trans (hσ.norm_trace_mul_le Δ)
  have h6 := (abs_le.mp h5).1
  rw [trace_mul_comm] at h1
  refine Real.le_sqrt_of_sq_le (h1.trans ?_)
  rw [h3]
  linarith

/-- Eq. (56). -/
theorem hs_rootOf_sub_le {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    matHsNorm (rootOf ρ - rootOf σ) ≤ √(trNorm (ρ - σ)) := by
  rw [rootOf_eq hρ, rootOf_eq hσ]
  exact Real.sqrt_le_sqrt (powers_stormer hρ hσ)

theorem hs_rootOf {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) : matHsNorm (rootOf ρ) = 1 := by
  have h1 : matHsNorm (rootOf ρ) ^ 2 = 1 := by
    rw [matHsNorm_sq, matHsNormSq, matInner, (rootOf_isHermitian ρ).eq, rootOf_mul_self hρ.psd, hρ.tr,
      Complex.one_re]
  exact (pow_eq_one_iff_of_nonneg (matHsNorm_nonneg _) two_ne_zero).mp h1

theorem norm_le_one_of_isometry {m : Type*} [Fintype m] [DecidableEq m] {J : Matrix m n ℂ} (hJ : Jᴴ * J = 1) :
    ‖J‖ ≤ 1 := by
  have h1 : ‖J‖ * ‖J‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, hJ]; exact norm_one_matrix_le
  nlinarith [norm_nonneg J]

end Distance

section Stationary
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A Q : Finset W}

omit [NeZero q] in
/-- The operator that gives an isometry with the identity on `A`. -/
theorem exists_place_eq_idOn (V : EmissionMap q Q (Q \ A)) :
    ∃ Z : Op (Q \ A ∪ Qᶜ : Finset W) q,
      memo Q (place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z) = idOn sdiff_subset V := by
  have hd : Disjoint (Q \ A) Qᶜ := disjoint_compl_right.mono_left sdiff_subset
  let e := join (R := fun _ : W => Fin q) hd rfl
  let Z' : Matrix (Part (fun _ : W => Fin q) (Q \ A) × Part (fun _ : W => Fin q) Qᶜ)
      (Part (fun _ : W => Fin q) (Q \ A) × Part (fun _ : W => Fin q) Qᶜ) ℂ :=
    of fun p p' => V (p.1, (p.2, p'.2)) p'.1
  refine ⟨Z'.submatrix e.symm e.symm, ?_⟩
  have h := memoryForm_place (R := fun _ : W => Fin q) (sdiff_subset : Q \ A ⊆ Q) hd
    (Z'.submatrix e.symm e.symm)
  rw [memo, h]
  congr 1
  rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rfl

/-- `H_vecJoint_mul` for a memory `Q` with the ends `A` and the complement of `Q`. -/
theorem H_vecJoint_memory (hA : A ⊆ Q) {T : Op W q} {M : Op Q q} {Z : Op (Q \ A ∪ Qᶜ : Finset W) q}
    (hM : Mᴴ * M = marg (R := fun _ : W => Fin q) Q T)
    (h : M * marg (R := fun _ : W => Fin q) Q (place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) (Z * Zᴴ)) = M) :
    H (ket (vecJoint (R := fun _ : W => Fin q) (place (R := fun _ : W => Fin q) Q M *
        place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z))) (both A ∪ orig (Q \ A)) =
      H (R := fun _ : W => Fin q) T (Q \ A) ∧
    (ket (vecJoint (R := fun _ : W => Fin q) (place (R := fun _ : W => Fin q) Q M *
        place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z))).trace = T.trace := by
  have key : ∀ (X : Finset W) (_ : A ∪ Q \ A = X) {M : Op X q}
      (_ : Mᴴ * M = marg (R := fun _ : W => Fin q) X T)
      (_ : M * marg (R := fun _ : W => Fin q) X (place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) (Z * Zᴴ)) = M),
      H (ket (vecJoint (R := fun _ : W => Fin q) (place (R := fun _ : W => Fin q) X M *
          place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z))) (both A ∪ orig (Q \ A)) =
        H (R := fun _ : W => Fin q) T (Q \ A) ∧
      (ket (vecJoint (R := fun _ : W => Fin q) (place (R := fun _ : W => Fin q) X M *
          place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z))).trace = T.trace := by
    rintro _ rfl M h1 h2
    have e : A ∪ Q \ A = Q := union_sdiff_of_subset hA
    exact PairedInformation.H_vecJoint_mul (R := fun _ : W => Fin q) disjoint_sdiff
      (by rw [e]; exact disjoint_compl_right) (by rw [e, union_compl])
      (disjoint_compl_right.mono_left sdiff_subset) (fun _ => 0) h1 h2
  exact key Q (union_sdiff_of_subset hA) hM h

/-- The isometry (204) on the canonical purification of the reduction. -/
theorem memo_emissionOp_mul {τ : Op W q} (hτ : τ.PosDef) (Q : Finset W) :
    memo Q (emissionOp Q τ) * rootOf (marg (R := fun _ : W => Fin q) Q τ) = memo Q (rootOf τ) := by
  set ν := marg (R := fun _ : W => Fin q) Q τ with hν
  have h1 := memoryForm_place_mul (R := fun _ : W => Fin q) (Q := Q) (emissionOp Q τ) (rootOf ν)
  have h2 : emissionOp Q τ * place (R := fun _ : W => Fin q) Q (rootOf ν) = rootOf τ := by
    rw [emissionOp, Matrix.mul_assoc, ← map_mul, invRootOf_mul_rootOf, suppOf_of_posDef (posDef_marg Q hτ),
      map_one, Matrix.mul_one]
  rw [h2] at h1
  exact h1.symm

/-- **The stationary error**, the first part of Eq. (277). The isometry `V` that approximates the isometry of
the reference `τ` for every input also carries the canonical purification of the reduction of `σ` close to
the canonical vector of `σ`. -/
theorem stationary_le {τ σ : Op W q} (hτ : τ.PosDef) (hτd : IsDensity τ) (hσ : IsDensity σ)
    {V : EmissionMap q Q (Q \ A)} (hV : Vᴴ * V = 1) {ε d : ℝ}
    (hε : ‖memo Q (emissionOp Q τ) - idOn sdiff_subset V‖ ≤ ε) (hd : √(trNorm (σ - τ)) ≤ d) :
    matHsNorm (memo Q (rootOf σ) - idOn sdiff_subset V * rootOf (marg (R := fun _ : W => Fin q) Q σ)) ≤
      2 * d + ε := by
  set ν := marg (R := fun _ : W => Fin q) Q τ with hν
  set μ := marg (R := fun _ : W => Fin q) Q σ with hμ
  set J := idOn (R := fun _ : W => Fin q) (sdiff_subset : Q \ A ⊆ Q) V with hJ
  have hνd : IsDensity ν := hτd.marg Q
  have hμd : IsDensity μ := hσ.marg Q
  have e : memo Q (rootOf σ) - J * rootOf μ = memo Q (rootOf σ - rootOf τ) +
      ((memo Q (emissionOp Q τ) - J) * rootOf ν + J * (rootOf ν - rootOf μ)) := by
    rw [memo_sub, Matrix.sub_mul, memo_emissionOp_mul hτ, Matrix.mul_sub]
    abel
  have b1 : matHsNorm (memo Q (rootOf σ - rootOf τ)) ≤ d := by
    have h1 := hs_memoryForm (splitAt (R := fun _ : W => Fin q) Q (rootOf σ - rootOf τ))
    rw [memo, h1, splitAt, ThermalSeparability.hs_reindex]
    exact (hs_rootOf_sub_le hσ.psd hτ.posSemidef).trans hd
  have b2 : matHsNorm ((memo Q (emissionOp Q τ) - J) * rootOf ν) ≤ ε := by
    refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
    rw [hs_rootOf hνd, mul_one]
    exact hε
  have b3 : matHsNorm (J * (rootOf ν - rootOf μ)) ≤ d := by
    refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
    have h1 : opNorm J ≤ 1 :=
      norm_le_one_of_isometry (idOn_isometry (R := fun _ : W => Fin q) sdiff_subset hV)
    refine (mul_le_of_le_one_left (matHsNorm_nonneg _) h1).trans ?_
    rw [ThermalSeparability.Analysis.hs_flip]
    refine (hs_rootOf_sub_le hμd.psd hνd.psd).trans ((Real.sqrt_le_sqrt ?_).trans hd)
    exact trNorm_marg_sub_le (R := fun _ : W => Fin q) Q σ τ
  rw [e]
  refine (ThermalSeparability.Analysis.hs_add _ _).trans ((add_le_add b1
    ((ThermalSeparability.Analysis.hs_add _ _).trans (add_le_add b2 b3))).trans (by linarith))

/-- **The paired information from the stationary error**, the second part of Eq. (277). -/
theorem cmi_le_of_stationary (hA : A ⊆ Q) {σ : Op W q} (hσ : IsDensity σ)
    {V : EmissionMap q Q (Q \ A)} (hV : Vᴴ * V = 1) {e : ℝ}
    (he : matHsNorm (memo Q (rootOf σ) -
      idOn sdiff_subset V * rootOf (marg (R := fun _ : W => Fin q) Q σ)) ≤ e) :
    cmi (ket (vecJoint (R := fun _ : W => Fin q) (rootOf σ))) (both A) (both Qᶜ) (orig (Q \ A)) ≤
      4 * (1 + 2 * #A * Real.log q) * √e := by
  set μ := marg (R := fun _ : W => Fin q) Q σ with hμ
  set J := idOn (R := fun _ : W => Fin q) (sdiff_subset : Q \ A ⊆ Q) V with hJ
  have hμd : IsDensity μ := hσ.marg Q
  have hJ1 : Jᴴ * J = 1 := idOn_isometry (R := fun _ : W => Fin q) sdiff_subset hV
  obtain ⟨Z, hZ⟩ := exists_place_eq_idOn (q := q) (A := A) (Q := Q) V
  set Zp := place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Z with hZp
  have hgram : marg (R := fun _ : W => Fin q) Q (Zpᴴ * Zp) = 1 := by rw [← memo_gram, hZ]; exact hJ1
  -- the comparison vector
  set N := place (R := fun _ : W => Fin q) Q (rootOf μ) *
    place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) Zᴴ with hN
  have hNadj : Nᴴ = Zp * place (R := fun _ : W => Fin q) Q (rootOf μ) := by
    rw [hN, conjTranspose_mul, ← place_conjTranspose, ← place_conjTranspose, conjTranspose_conjTranspose,
      (rootOf_isHermitian μ).eq]
  have hmN : memo Q Nᴴ = J * rootOf μ := by
    have h1 := memoryForm_place_mul (R := fun _ : W => Fin q) (Q := Q) Zp (rootOf μ)
    rw [hNadj]
    exact h1.trans (congrArg (fun X => X * rootOf μ) hZ)
  have hdist : vnorm (vecJoint (R := fun _ : W => Fin q) (rootOf σ) -
      vecJoint (R := fun _ : W => Fin q) N) ≤ e := by
    have h1 := hs_memoryForm (splitAt (R := fun _ : W => Fin q) Q (rootOf σ - Nᴴ))
    rw [splitAt, ThermalSeparability.hs_reindex] at h1
    have h2 : matHsNorm (rootOf σ - N) = matHsNorm (rootOf σ - Nᴴ) := by
      rw [← matHsNorm_conjTranspose, conjTranspose_sub, (rootOf_isHermitian σ).eq]
    have h3 := PairedInformation.vnorm_vecJoint (R := fun _ : W => Fin q) (rootOf σ - N)
    rw [PairedInformation.vecJoint_sub] at h3
    rw [h3, h2, ← h1]
    change matHsNorm (memo Q (rootOf σ - Nᴴ)) ≤ e
    rwa [memo_sub, hmN]
  obtain ⟨k1, k2⟩ := H_vecJoint_memory hA (T := σ) (M := rootOf μ) (Z := Zᴴ)
    (by rw [(rootOf_isHermitian μ).eq, rootOf_mul_self hμd.psd]) (by
      have h1 : place (R := fun _ : W => Fin q) (Q \ A ∪ Qᶜ) (Zᴴ * Zᴴᴴ) = Zpᴴ * Zp := by
        rw [conjTranspose_conjTranspose, map_mul, place_conjTranspose]
      rw [h1, hgram, Matrix.mul_one])
  have hΦ := isDensity_canonical (R := fun _ : W => Fin q) hσ
  have hΨ : IsDensity (ket (vecJoint (R := fun _ : W => Fin q) N)) := ⟨ket_posSemidef _, k2.trans hσ.tr⟩
  -- the entropy of the buffer
  have hB : H (ket (vecJoint (R := fun _ : W => Fin q) N)) (orig (Q \ A)) =
      H (R := fun _ : W => Fin q) σ (Q \ A) := by
    have h1 : marg (R := fun _ : W => Fin q) Q (N * Nᴴ) = μ := by
      have h2 : N * Nᴴ = place (R := fun _ : W => Fin q) Q (rootOf μ) * (Zpᴴ * Zp) *
          place (R := fun _ : W => Fin q) Q (rootOf μ) := by
        rw [hNadj, hN, place_conjTranspose]; simp only [Matrix.mul_assoc]; rfl
      rw [h2, marg_mul_place, marg_place_mul, hgram, Matrix.mul_one, rootOf_mul_self hμd.psd]
    have h3 := H_vecJoint_orig (R := fun _ : W => Fin q) N (Q \ A)
    rw [h3, H, H, ← margSub_marg (R := fun _ : W => Fin q) (sdiff_subset : Q \ A ⊆ Q), h1, hμ, margSub_marg]
  have hu : trNorm (ket (vecJoint (R := fun _ : W => Fin q) (rootOf σ)) -
      ket (vecJoint (R := fun _ : W => Fin q) N)) / 2 ≤ e := by
    have h1 := trNorm_ket_sub_le (vnorm_canonical (R := fun _ : W => Fin q) hσ) (vnorm_eq_one_of_isDensity hΨ)
    linarith
  have h1 := (le_abs_self _).trans (H_continuity hΦ hΨ (both A) (orig (Q \ A)) hu)
  rw [k1, hB, sub_self, sub_zero] at h1
  have h2 : ∑ i ∈ both A, Real.log (Fintype.card (Doubled (fun _ : W => Fin q) i)) = 2 * #A * Real.log q := by
    rw [sum_congr rfl fun i _ => by rw [Fintype.card_fin], sum_const, both, card_product, card_univ,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  rw [h2] at h1
  rw [cmi_vecJoint_both (R := fun _ : W => Fin q) (rootOf_isHermitian σ) disjoint_sdiff
    (by rw [union_sdiff_of_subset hA])]
  linarith

end Stationary

section Channel
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A Q : Finset W}

/-- The Kraus matrices of the recovery channel: the isometry (204), and then the copy of the complement is
discarded. -/
def recKr (Q : Finset W) (M : Op W q) (d : Part (fun _ : W => Fin q) Qᶜ) :
    Matrix (W → Fin q) (Part (fun _ : W => Fin q) Q) ℂ :=
  of fun w p => M w (glue (R := fun _ : W => Fin q) Q (p, d))

omit [NeZero q] in
theorem recKr_apply (M : Op W q) (Y : Op Q q) :
    ∑ d, recKr Q M d * Y * (recKr Q M d)ᴴ = M * place (R := fun _ : W => Fin q) Q Y * Mᴴ := by
  ext w w'
  rw [Matrix.sum_apply, Matrix.mul_apply, ← (glue (R := fun _ : W => Fin q) Q).sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (glue (R := fun _ : W => Fin q) Q).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun p' _ => ?_
  rw [sum_eq_single d]
  · rw [place_glue_apply, if_pos rfl]; rfl
  · intro d' _ hd'
    rw [place_glue_apply, if_neg hd', mul_zero]
  · intro h; exact absurd (mem_univ d) h

omit [NeZero q] in
theorem recKr_gram (M : Op W q) :
    ∑ d, (recKr Q M d)ᴴ * recKr Q M d = marg (R := fun _ : W => Fin q) Q (Mᴴ * M) := by
  ext p p'
  rw [Matrix.sum_apply, marg_apply]
  rfl

omit [NeZero q] in
/-- The relative entropy with respect to the exponential of `G` decreases under the partial trace. -/
theorem divExp_marg_le {G : Op W q} {G' : Op Q q} (hG : G.IsHermitian) (hG' : G'.IsHermitian)
    (htr : (NormedSpace.exp G).trace = 1)
    (hm : NormedSpace.exp G' = marg (R := fun _ : W => Fin q) Q (NormedSpace.exp G)) {ρ : Op W q}
    (hρ : IsDensity ρ) : divExp G' (marg (R := fun _ : W => Fin q) Q ρ) ≤ divExp G ρ := by
  have hρ' := hρ.marg (R := fun _ : W => Fin q) Q
  have htr' : (NormedSpace.exp G').trace = 1 := by rw [hm, trace_marg, htr]
  rw [← state_entropy_eq hG' htr' hρ', ← state_entropy_eq hG htr hρ]
  refine (Gibbs.restrict_entropy (place (R := fun _ : W => Fin q) Q) (covered_exp hG htr _) (fun X => ?_)
    fun X => ?_).2
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat]
    exact trace_marg_mul (R := fun _ : W => Fin q) Q ρ X
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat, hm]
    exact trace_marg_mul (R := fun _ : W => Fin q) Q (NormedSpace.exp G) X

omit [NeZero q] in
theorem memo_adj_mul (M N : Op W q) : (memo Q M)ᴴ * memo Q N = marg (R := fun _ : W => Fin q) Q (Mᴴ * N) := by
  ext p p'
  rw [marg_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_congr rfl fun p _ => Fintype.sum_prod_type _,
    sum_congr rfl fun p _ => sum_comm, sum_comm]
  refine sum_congr rfl fun d' _ => ?_
  rw [Matrix.mul_apply, ← (glue (R := fun _ : W => Fin q) Q).sum_comp, Fintype.sum_prod_type]
  rfl

omit [NeZero q] in
theorem memo_place_mul (T : Op Q q) (Z : Op W q) : memo Q (place (R := fun _ : W => Fin q) Q T * Z) =
    (T ⊗ₖ (1 : Matrix (Emitted q Q) (Emitted q Q) ℂ)) * memo Q Z := by
  ext ⟨p, d⟩ p'
  change (place (R := fun _ : W => Fin q) Q T * Z) (glue (R := fun _ : W => Fin q) Q (p, d.1))
    (glue (R := fun _ : W => Fin q) Q (p', d.2)) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (glue (R := fun _ : W => Fin q) Q).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single d.1 (fun e _ he => by rw [place_glue_apply, if_neg he.symm, zero_mul])
    (fun h => absurd (mem_univ _) h), sum_eq_single d (fun e _ he => by
      rw [kroneckerMap_apply, one_apply_ne he.symm, mul_zero, zero_mul]) (fun h => absurd (mem_univ _) h),
    place_glue_apply, if_pos rfl, kroneckerMap_apply, one_apply_eq, mul_one]
  rfl

omit [NeZero q] in
/-- **The recovery channel in the Heisenberg picture.** If the isometry given by `M` is close to an isometry
that acts on the registers in `S` only, the channel nearly preserves the operators on the other registers `P`
of the memory, Eq. (283). -/
theorem norm_heisenberg_le {P S : Finset W} (hP : P ⊆ Q) (hS : S ⊆ Q) (hPS : Disjoint P S) {M : Op W q}
    (hM : (memo Q M)ᴴ * memo Q M = 1)
    {V : EmissionMap q Q S} (hV : Vᴴ * V = 1) {ε : ℝ}
    (hε : ‖memo Q M - idOn hS V‖ ≤ ε) (K : Op P q) :
    ‖marg (R := fun _ : W => Fin q) Q (Mᴴ * place (R := fun _ : W => Fin q) P K * M) -
      placeSub (R := fun _ : W => Fin q) hP K‖ ≤ 2 * ε * ‖K‖ := by
  set J := memo Q M with hJ
  set J' := idOn (R := fun _ : W => Fin q) hS V with hJ'
  set K₂ := placeSub (R := fun _ : W => Fin q) hP K with hK₂
  set K' := K₂ ⊗ₖ (1 : Matrix (Emitted q Q) (Emitted q Q) ℂ) with hK'
  have hJ1 : J'ᴴ * J' = 1 := idOn_isometry (R := fun _ : W => Fin q) hS hV
  have n1 : ‖J‖ ≤ 1 := norm_le_one_of_isometry hM
  have n2 : ‖J'‖ ≤ 1 := norm_le_one_of_isometry hJ1
  have n3 : ‖J'ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact n2
  have nK : ‖K'‖ ≤ ‖K‖ := by
    have k1 : ‖K₂‖ ≤ ‖K‖ := norm_placeSub_le (R := fun _ : W => Fin q) hP K
    have k2 : ‖(1 : Matrix (Emitted q Q) (Emitted q Q) ℂ)‖ ≤ 1 := norm_one_matrix_le
    rw [hK']
    refine (norm_kron_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) k2).trans k1)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have e1 : marg (R := fun _ : W => Fin q) Q (Mᴴ * place (R := fun _ : W => Fin q) P K * M) =
      Jᴴ * K' * J := by
    rw [Matrix.mul_assoc, ← memo_adj_mul, ← place_placeSub (R := fun _ : W => Fin q) hP K, memo_place_mul,
      Matrix.mul_assoc]
  have e2 : K' * J' = J' * K₂ := idOn_comm (R := fun _ : W => Fin q) hS hP hPS V K
  have e3 : J'ᴴ * K' * J' = K₂ := by rw [Matrix.mul_assoc, e2, ← Matrix.mul_assoc, hJ1, Matrix.one_mul]
  have e4 : Jᴴ * K' * J - K₂ = (J - J')ᴴ * K' * J + J'ᴴ * K' * (J - J') := by
    rw [← e3, conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have b1 : ‖(J - J')ᴴ * K' * J‖ ≤ ε * ‖K‖ := by
    refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) n1).trans ?_)
    refine (l2_opNorm_mul _ _).trans (mul_le_mul ?_ nK (norm_nonneg _) hε0)
    rw [l2_opNorm_conjTranspose]; exact hε
  have b2 : ‖J'ᴴ * K' * (J - J')‖ ≤ ‖K‖ * ε := by
    refine (l2_opNorm_mul _ _).trans (mul_le_mul ?_ hε (norm_nonneg _) (norm_nonneg _))
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n3).trans nK)
  rw [e1, e4]
  exact (norm_add_le _ _).trans ((add_le_add b1 b2).trans (by linarith))

end Channel

section Pressure
variable {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {U C P : Finset W} {Kc : Op C q}

/-- The reduction of an operator that is trivial off `C`. -/
theorem supportedOn_place_marg {τ : Op W q} (hC : SupportedOn C τ) (Q : Finset W) :
    SupportedOn (C ∩ Q) (place (R := fun _ : W => Fin q) Q (marg (R := fun _ : W => Fin q) Q τ)) := by
  have h3 := spread_marg Q τ
  rw [GibbsMarkov.spread] at h3
  have h4 : (Fintype.card (Part (fun _ : W => Fin q) Qᶜ) : ℂ) ≠ 0 := by
    rw [GibbsMarkov.card_word]
    exact_mod_cast pow_ne_zero _ (NeZero.ne q)
  have h5 := congrArg (fun X => (Fintype.card (Part (fun _ : W => Fin q) Qᶜ) : ℂ) • X) h3
  dsimp only at h5
  rw [smul_smul, mul_inv_cancel₀ h4, one_smul] at h5
  rw [h5]
  refine ((hC.expect Qᶜ).smul _).mono fun x hx => ?_
  rw [mem_sdiff, mem_compl, not_not] at hx
  exact mem_inter.mpr hx

omit [NeZero q] in
theorem supportedOn_rootOf {M : Op W q} (hM : M.PosSemidef) (h : SupportedOn C M) :
    SupportedOn C (rootOf M) := by
  rw [rootOf_eq hM]
  exact LinkedCutAux.supportedOn_of_commute fun B hB =>
    commute_hermFn hM.1 (hB.commute h disjoint_compl_left) _

/-- The isometry of a density that is trivial off `C`. -/
theorem supportedOn_emissionOp {τ : Op W q} (hτ : τ.PosDef) (hC : SupportedOn C τ) (Q : Finset W) :
    SupportedOn C (emissionOp Q τ) := by
  set ν := marg (R := fun _ : W => Fin q) Q τ with hν
  have hνp : ν.PosDef := posDef_marg Q hτ
  have h1 : rootOf (place (R := fun _ : W => Fin q) Q ν) = place (R := fun _ : W => Fin q) Q (rootOf ν) :=
    rootOf_unique (posSemidef_place Q (rootOf_posSemidef ν))
      (by rw [← map_mul, rootOf_mul_self hνp.posSemidef])
  have h2 : SupportedOn C (place (R := fun _ : W => Fin q) Q (rootOf ν)) := by
    rw [← h1]
    exact supportedOn_rootOf (posSemidef_place Q hνp.posSemidef)
      ((supportedOn_place_marg hC Q).mono inter_subset_left)
  have h3 : place (R := fun _ : W => Fin q) Q (rootOf ν) *
      place (R := fun _ : W => Fin q) Q (invRootOf ν) = 1 := by
    rw [← map_mul]
    have := suppOf_of_posDef hνp
    rw [suppOf] at this
    rw [this, map_one]
  exact (supportedOn_rootOf hτ.posSemidef hC).mul (h2.of_mul_eq_one h3)

/-- The logarithm of the reduction of a density that is trivial off `C`. -/
theorem supportedOn_log_marg {τ : Op W q} (hτ : τ.PosDef) (hC : SupportedOn C τ) (Q : Finset W) :
    SupportedOn (C ∩ Q) (place (R := fun _ : W => Fin q) Q (hermFn (posDef_marg Q hτ).1 Real.log)) := by
  set ν := marg (R := fun _ : W => Fin q) Q τ with hν
  have hνp : ν.PosDef := posDef_marg Q hτ
  set G := hermFn hνp.1 Real.log with hG
  have hGh : (place (R := fun _ : W => Fin q) Q G).IsHermitian := by
    rw [IsHermitian, ← place_conjTranspose, (hermFn_isHermitian hνp.1 _).eq]
  have h1 : place (R := fun _ : W => Fin q) Q ν = NormedSpace.exp (place (R := fun _ : W => Fin q) Q G) := by
    rw [place_eq_embed, place_eq_embed, ← embed_exp, exp_hermFn_log hνp]
  have hS : (place (R := fun _ : W => Fin q) Q ν).IsHermitian := by
    rw [IsHermitian, ← place_conjTranspose, hνp.1.eq]
  rw [← hermFn_log_exp hGh hS h1]
  exact LinkedCutAux.supportedOn_of_commute fun B hB =>
    commute_hermFn hS (hB.commute (supportedOn_place_marg hC Q) disjoint_compl_left) _

/-- The recovered state: the isometry of `τ` is applied to the reduction of `ρ` to the memory, and the copy of
the complement is discarded. -/
def recovered (Q : Finset W) (τ ρ : Op W q) : Op W q :=
  emissionOp Q τ * place (R := fun _ : W => Fin q) Q (marg (R := fun _ : W => Fin q) Q ρ) * (emissionOp Q τ)ᴴ

/-- **The two uses of data processing** in the proof of Corollary 2, Eq. (284). The states `ρ` and `σ` give
the same expectation of `log τ_Q`. -/
theorem freeEnt_recovered_ge {Q : Finset W} {τ Kh ρ σ : Op W q} (hτ : τ.PosDef) (htr : τ.trace = 1) {ε₀ : ℝ}
    (hlog : ‖hermFn hτ.1 Real.log + Kh + (Reg.pressure Kh : ℂ) • 1‖ ≤ ε₀) (hρ : IsDensity ρ)
    (hσ : IsDensity σ)
    (h : (marg (R := fun _ : W => Fin q) Q ρ * hermFn (posDef_marg Q hτ).1 Real.log).trace =
      (marg (R := fun _ : W => Fin q) Q σ * hermFn (posDef_marg Q hτ).1 Real.log).trace) :
    IsDensity (recovered Q τ ρ) ∧ freeEnt Kh σ + H (R := fun _ : W => Fin q) ρ Q -
      H (R := fun _ : W => Fin q) σ Q - 2 * ε₀ ≤ freeEnt Kh (recovered Q τ ρ) := by
  have hνp := posDef_marg Q hτ
  have hGh := hermFn_isHermitian hτ.1 Real.log
  have hGh' := hermFn_isHermitian hνp.1 Real.log
  have eG := exp_hermFn_log hτ
  have eG' := exp_hermFn_log hνp
  have hM := emission_op_isometry hτ Q
  rw [memo_gram] at hM
  have hrec : ∑ d, recKr Q (emissionOp Q τ) d * NormedSpace.exp (hermFn hνp.1 Real.log) *
      (recKr Q (emissionOp Q τ) d)ᴴ = NormedSpace.exp (hermFn hτ.1 Real.log) := by
    have h1 : (emissionOp Q τ)ᴴ = place (R := fun _ : W => Fin q) Q
        (invRootOf (marg (R := fun _ : W => Fin q) Q τ)) * rootOf τ := by
      rw [emissionOp, conjTranspose_mul, (rootOf_isHermitian τ).eq, ← place_conjTranspose,
        (invRootOf_isHermitian _).eq]
    rw [recKr_apply, eG, eG', h1, emissionOp]
    set ν := marg (R := fun _ : W => Fin q) Q τ
    calc _ = rootOf τ * place (R := fun _ : W => Fin q) Q (invRootOf ν * ν * invRootOf ν) * rootOf τ := by
          rw [map_mul, map_mul]; simp only [Matrix.mul_assoc]
      _ = τ := by
          rw [invRootOf_mul_mul hνp.posSemidef, suppOf_of_posDef hνp, map_one, Matrix.mul_one,
            rootOf_mul_self hτ.posSemidef]
  obtain ⟨hZd, d1⟩ := divExp_kraus_le (T := recKr Q (emissionOp Q τ)) (by rw [recKr_gram, hM]) hGh hGh'
    (by rw [eG', trace_marg, htr]) hrec (hρ.marg (R := fun _ : W => Fin q) Q)
  have d2 := divExp_marg_le hGh hGh' (by rw [eG, htr]) (by rw [eG', eG]) hσ
  rw [recKr_apply] at hZd d1
  refine ⟨hZd, ?_⟩
  have a1 := (abs_le.mp (abs_freeEnt_add_divExp_le hlog hZd)).1
  have a2 := (abs_le.mp (abs_freeEnt_add_divExp_le hlog hσ)).2
  simp only [divExp] at d1 d2 a1 a2
  rw [h] at d1
  rw [recovered, H, H]
  linarith

/-- The expectations of the operators on `P` in the recovered state, Eq. (283). -/
theorem abs_trace_recovered_sub_le {Q S : Finset W} (hP : P ⊆ Q) (hS : S ⊆ Q) (hPS : Disjoint P S)
    {τ ρ : Op W q} (hτ : τ.PosDef) (hρ : IsDensity ρ)
    {V : EmissionMap q Q S} (hV : Vᴴ * V = 1) {ε : ℝ}
    (hε : ‖memo Q (emissionOp Q τ) - idOn hS V‖ ≤ ε) (K : Op P q) :
    |(place (R := fun _ : W => Fin q) P K * recovered Q τ ρ).trace.re -
      (place (R := fun _ : W => Fin q) P K * ρ).trace.re| ≤ 2 * ε * ‖K‖ := by
  set M := emissionOp Q τ with hM
  set KU := place (R := fun _ : W => Fin q) P K with hKU
  set XQ := marg (R := fun _ : W => Fin q) Q ρ with hXQ
  have h1 : (KU * recovered Q τ ρ).trace = (marg (R := fun _ : W => Fin q) Q (Mᴴ * KU * M) * XQ).trace := by
    rw [trace_marg_mul, recovered, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rfl
  have h2 : (KU * ρ).trace = (placeSub (R := fun _ : W => Fin q) hP K * XQ).trace := by
    rw [trace_mul_comm, trace_mul_comm _ XQ, hXQ, trace_marg_mul, place_placeSub]
  rw [h1, h2, ← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul]
  refine (Complex.abs_re_le_norm _).trans
    (((hρ.marg (R := fun _ : W => Fin q) Q).norm_trace_mul_le _).trans ?_)
  exact norm_heisenberg_le hP hS hPS (emission_op_isometry hτ Q) hV hε K

theorem trace_place_mul_spread (X : Op U q) (K : Op U q) :
    (place (R := fun _ : W => Fin q) U K * spread U X).trace = (K * X).trace := by
  rw [trace_mul_comm, ← trace_marg_mul, marg_spread_self, trace_mul_comm]

/-- The count of the unused registers. -/
theorem entropy_count {Q : Finset W} (hUQ : U ⊆ Q) (hCQ : C ∩ Q = U ∩ C) {X : Op U q} {Y : Op C q}
    (hX : IsDensity X) (hY : IsDensity Y)
    (h : margSub (R := fun _ : W => Fin q) (inter_subset_left : U ∩ C ⊆ U) X =
      margSub (R := fun _ : W => Fin q) (inter_subset_right : U ∩ C ⊆ C) Y) :
    ent (spread C Y) + H (R := fun _ : W => Fin q) (spread U X) Q -
        H (R := fun _ : W => Fin q) (spread C Y) Q =
      ent X + ent Y - ent (margSub (R := fun _ : W => Fin q) (inter_subset_left : U ∩ C ⊆ U) X) +
        ((Fintype.card W : ℝ) - #(U ∪ C)) * Real.log q := by
  have hJQ : U ∩ C ⊆ Q := inter_subset_left.trans hUQ
  have hXJ := isDensity_margSub (R := fun _ : W => Fin q) (inter_subset_left : U ∩ C ⊆ U) hX
  have e2 : ent (spread C Y) = ent Y + #(univ \ C) * Real.log q := by
    rw [← H_univ (R := fun _ : W => Fin q) (spread C Y)]; exact H_spread (subset_univ C) hY
  have e3 : H (R := fun _ : W => Fin q) (spread C Y) Q =
      ent (margSub (R := fun _ : W => Fin q) (inter_subset_left : U ∩ C ⊆ U) X) +
        #(Q \ (U ∩ C)) * Real.log q := by
    rw [← H_spread hJQ hXJ, H, H]
    congr 1
    refine marg_eq_of_supportedOn (supportedOn_spread C Y) (supportedOn_spread _ _) hJQ
      (by rw [inter_comm, hCQ]) inter_subset_right ?_
    rw [marg_spread_self, h, ← margSub_marg (R := fun _ : W => Fin q) (inter_subset_right : U ∩ C ⊆ C),
      marg_spread_self]
  have h1 := card_sdiff_add_card_eq_card hUQ
  have h2 := card_sdiff_add_card_eq_card (subset_univ C)
  have h3 := card_sdiff_add_card_eq_card hJQ
  have h4 := card_union_add_card_inter U C
  rw [card_univ] at h2
  have k1 : (#(Q \ U) : ℝ) + #U = #Q := by exact_mod_cast h1
  have k2 : (#(univ \ C) : ℝ) + #C = Fintype.card W := by exact_mod_cast h2
  have k3 : (#(Q \ (U ∩ C)) : ℝ) + #(U ∩ C) = #Q := by exact_mod_cast h3
  have k4 : (#(U ∪ C) : ℝ) + #(U ∩ C) = #U + #C := by exact_mod_cast h4
  have k5 : (Fintype.card W : ℝ) - #(U ∪ C) = #(Q \ U) + #(univ \ C) - #(Q \ (U ∩ C)) := by linarith
  rw [H_spread hUQ hX, e2, e3, k5]
  ring

/-- **Compatible pressures from a uniform recovery**, the proof of Corollary 2. The Hamiltonian `K₁` acts on
`P ⊆ U`, and `Kc` acts on `C`. The memory `Q` consists of all registers but those in `C \ U`. Suppose that the
density `τ` is trivial off `C` and close to the Gibbs state of `Kc`, and that its isometry (204) is close to
an isometry that acts only on registers `S` disjoint from `P`. -/
theorem compatiblePressure_of_recovery {Q S : Finset W} (hQ : Q = (C \ U)ᶜ) (hS : S ⊆ Q) (hPS : Disjoint P S)
    {τ : Op W q} (hτ : τ.PosDef)
    (htr : τ.trace = 1) (hτC : SupportedOn C τ) (hPU : P ⊆ U) {K₁ : Op P q} (hK : K₁.IsHermitian)
    (hKc : Kc.IsHermitian) {ε₀ ε : ℝ}
    (hlog : ‖hermFn hτ.1 Real.log + place (R := fun _ : W => Fin q) C Kc +
      (Reg.pressure (place (R := fun _ : W => Fin q) C Kc) : ℂ) • 1‖ ≤ ε₀)
    {V : EmissionMap q Q S} (hV : Vᴴ * V = 1)
    (hε : ‖memo Q (emissionOp Q τ) - idOn hS V‖ ≤ ε) :
    CompatiblePressure (R := fun _ : W => Fin q) (placeSub (R := fun _ : W => Fin q) hPU K₁) Kc
      (2 * ε₀ + 2 * ε * ‖K₁‖) := by
  intro X Y hX hY hXY
  have hUQ : U ⊆ Q := fun x hx => by
    rw [hQ, mem_compl, mem_sdiff]; exact fun h => h.2 hx
  have hCQ : C ∩ Q = U ∩ C := by
    ext x
    rw [hQ, mem_inter, mem_inter, mem_compl, mem_sdiff]
    tauto
  have hJQ : U ∩ C ⊆ Q := inter_subset_left.trans hUQ
  have hρd : IsDensity (spread U X) := isDensity_spread hX
  have hσd : IsDensity (spread C Y) := isDensity_spread hY
  have eU : marg (R := fun _ : W => Fin q) U (spread U X) = X := marg_spread_self X
  have eC : marg (R := fun _ : W => Fin q) C (spread C Y) = Y := marg_spread_self Y
  -- the logarithm of the reduction sees only the common part
  have hs : SupportedOn (U ∩ C)
      (place (R := fun _ : W => Fin q) Q (hermFn (posDef_marg Q hτ).1 Real.log)) := by
    rw [← hCQ]; exact supportedOn_log_marg hτ hτC Q
  have eJ : marg (R := fun _ : W => Fin q) (U ∩ C) (spread U X) =
      marg (R := fun _ : W => Fin q) (U ∩ C) (spread C Y) := by
    rw [← margSub_marg (R := fun _ : W => Fin q) (inter_subset_left : U ∩ C ⊆ U), eU, hXY,
      ← margSub_marg (R := fun _ : W => Fin q) (inter_subset_right : U ∩ C ⊆ C), eC]
  have t1 : (marg (R := fun _ : W => Fin q) Q (spread U X) * hermFn (posDef_marg Q hτ).1 Real.log).trace =
      (marg (R := fun _ : W => Fin q) Q (spread C Y) * hermFn (posDef_marg Q hτ).1 Real.log).trace := by
    rw [trace_marg_mul, trace_marg_mul, ← place_restrict hs, ← trace_marg_mul, ← trace_marg_mul, eJ]
  obtain ⟨hZd, a1⟩ := freeEnt_recovered_ge hτ htr hlog hρd hσd t1
  have a2 := abs_le.mp (abs_trace_recovered_sub_le (hPU.trans hUQ) hS hPS hτ hρd hV hε K₁)
  have hK' : (placeSub (R := fun _ : W => Fin q) hPU K₁).IsHermitian :=
    placeSub_isHermitian (R := fun _ : W => Fin q) hPU hK
  have p1 : Reg.pressure (place (R := fun _ : W => Fin q) P K₁ + place (R := fun _ : W => Fin q) C Kc) =
      Reg.pressure (totalHam (R := fun _ : W => Fin q) (placeSub (R := fun _ : W => Fin q) hPU K₁) Kc) +
        ((Fintype.card W : ℝ) - #(U ∪ C)) * Real.log q := by
    have k1 : place (R := fun _ : W => Fin q) P K₁ + place (R := fun _ : W => Fin q) C Kc =
        place (R := fun _ : W => Fin q) (U ∪ C)
          (totalHam (R := fun _ : W => Fin q) (placeSub (R := fun _ : W => Fin q) hPU K₁) Kc) := by
      rw [totalHam, map_add, place_placeSub, place_placeSub, place_placeSub]
    have k2 := pressure_place (A := U ∪ C) (totalHam_isHermitian (R := fun _ : W => Fin q) hK' hKc)
    rw [k1]
    exact k2
  have hKh : (place (R := fun _ : W => Fin q) P K₁ + place (R := fun _ : W => Fin q) C Kc).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, ← place_conjTranspose, ← place_conjTranspose, hK.eq, hKc.eq]
  have v := ent_sub_le_pressure hKh hZd
  have t2 := congrArg Complex.re (trace_place_mul_spread Y Kc)
  have t3 := congrArg Complex.re (trace_place_mul_spread X (placeSub (R := fun _ : W => Fin q) hPU K₁))
  rw [place_placeSub] at t3
  have c := entropy_count hUQ hCQ hX hY hXY
  rw [p1, Matrix.add_mul, trace_add, Complex.add_re] at v
  simp only [freeEnt] at a1 ⊢
  linarith [a2.1, a2.2]

end Pressure

/-! ### Restoring a line with exact roots on both sides -/

section Patch
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] [DecidableEq B] (P : CoreHam L q r₀ b B)
  {l : List (Finset (Site L))} (hl : l.Nodup) {Ω : Finset (Site L) → Finset (Site L)} (hΩ : ∀ Z ∈ l, Z ⊆ Ω Z)

/-- The flow that restores the terms in the list `l`, with the exact Gibbs root of all other terms at the
start. The generator at `Z` uses the terms in the region `Ω Z`. -/
def cutPatch : Patchwork (Site L) q (Finset (Site L) ⊕ B) where
  S := P.dom
  root := (P.F \ l.toFinset).disjSum univ
  order := l.map Sum.inl
  nodup := hl.map Sum.inl_injective
  notMem_root a ha h := by
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    exact (mem_sdiff.mp (inl_mem_disjSum.mp h)).2 (List.mem_toFinset.mpr hZ)
  k := ⟨P.op, P.op_isHermitian, P.supportedOn_op⟩
  Ω := Sum.elim Ω P.core
  subset a ha := by
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    exact hΩ Z hZ

/-- The ordinary terms that are present when `Z` is restored. -/
def present (P : CoreHam L q r₀ b B) (l : List (Finset (Site L))) (Z : Finset (Site L)) :
    Finset (Finset (Site L)) := P.F \ l.toFinset ∪ (l.takeWhile fun Z' => decide (Z' ≠ Z)).toFinset

omit [Fintype B] [DecidableEq B] in
theorem present_subset (hF : ∀ Z ∈ l, Z ∈ P.F) (Z : Finset (Site L)) : present P l Z ⊆ P.F :=
  union_subset sdiff_subset fun _ h => hF _ ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp h))

theorem before_cutPatch (Z : Finset (Site L)) : (cutPatch P hl hΩ).before (Sum.inl Z) =
    (present P l Z).disjSum univ := by
  have e : ((l.map Sum.inl).takeWhile fun c : Finset (Site L) ⊕ B => decide (c ≠ Sum.inl Z)).toFinset =
      ((l.takeWhile fun Z' => decide (Z' ≠ Z)).toFinset).disjSum ∅ := by
    rw [List.takeWhile_map]
    ext o
    cases o <;> simp [Function.comp_def]
  rw [Schedule.before]
  change (P.F \ l.toFinset).disjSum univ ∪
    ((l.map Sum.inl).takeWhile fun c => decide (c ≠ Sum.inl Z)).toFinset = _
  rw [e, present]
  ext o
  cases o <;> simp

theorem Hex_cutPatch (Z : Finset (Site L)) : (cutPatch P hl hΩ).Hex (Sum.inl Z) =
    (P.part (present P l Z) fun _ => True).total := by
  rw [Patchwork.Hex, before_cutPatch, sum_disjSum, CoreHam.part_total, filter_true]
  rfl

theorem Hres_cutPatch (Z : Finset (Site L)) : (cutPatch P hl hΩ).Hres (Sum.inl Z) =
    (P.part (present P l Z) fun _ => True).ham (Ω Z) := by
  rw [Patchwork.Hres, before_cutPatch, sum_filter, sum_disjSum, CoreHam.ham, ← sum_filter, ← sum_filter]
  congr 1

theorem K_cutPatch (hF : ∀ Z ∈ l, Z ∈ P.F) : (cutPatch P hl hΩ).K = P.total := by
  have h : (cutPatch P hl hΩ).atoms = P.F.disjSum univ := by
    have h1 : (cutPatch P hl hΩ).anchors = l.toFinset.disjSum ∅ := by
      ext o
      change o ∈ (l.map Sum.inl).toFinset ↔ _
      cases o <;> simp
    rw [Schedule.atoms, h1]
    ext o
    change o ∈ (P.F \ l.toFinset).disjSum univ ∪ _ ↔ _
    cases o with
    | inl Z =>
      simp only [mem_union, inl_mem_disjSum, mem_sdiff, List.mem_toFinset]
      constructor
      · rintro (h | h)
        exacts [h.1, hF Z h]
      · intro h
        by_cases h2 : Z ∈ l
        exacts [Or.inr h2, Or.inl ⟨h, h2⟩]
    | inr i => simp
  rw [Patchwork.K, Ops.K, h, sum_disjSum]
  rfl

theorem sum_anchors_cutPatch : ∑ a ∈ (cutPatch P hl hΩ).anchors, ‖(cutPatch P hl hΩ).k a‖ =
    ∑ Z ∈ l.toFinset, ‖P.H.term Z‖ := by
  have h1 : (cutPatch P hl hΩ).anchors = l.toFinset.disjSum ∅ := by
    ext o
    change o ∈ (l.map Sum.inl).toFinset ↔ _
    cases o <;> simp
  rw [h1, sum_disjSum, sum_empty, add_zero]
  rfl

end Patch

section Sides
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] [DecidableEq B] (P : CoreHam L q r₀ b B)
  {l : List (Finset (Site L))} (hl : l.Nodup) {Ω : Finset (Site L) → Finset (Site L)} (hΩ : ∀ Z ∈ l, Z ⊆ Ω Z)
  (Λ : Finset (Site L))

/-- The Hamiltonian of the terms inside `Λ`. -/
def leftHam (l : List (Finset (Site L))) : CoreHam L q r₀ b B :=
  P.part {Z ∈ P.F \ l.toFinset | Z ⊆ Λ} fun i => P.core i ⊆ Λ

/-- The Hamiltonian of the other terms at the start of the flow. -/
def rightHam (l : List (Finset (Site L))) : CoreHam L q r₀ b B :=
  P.part {Z ∈ P.F \ l.toFinset | ¬ Z ⊆ Λ} fun i => ¬ P.core i ⊆ Λ

omit [DecidableEq B] in
theorem K₀_cutPatch : (cutPatch P hl hΩ).K₀ = (leftHam P Λ l).total + (rightHam P Λ l).total := by
  have h1 : (cutPatch P hl hΩ).K₀ = ∑ Z ∈ P.F \ l.toFinset, P.H.term Z + ∑ i, P.big i := by
    change ∑ a ∈ (P.F \ l.toFinset).disjSum univ, P.op a = _
    rw [sum_disjSum]; rfl
  rw [h1, leftHam, rightHam, CoreHam.part_total, CoreHam.part_total,
    ← sum_filter_add_sum_filter_not (P.F \ l.toFinset) fun Z => Z ⊆ Λ,
    ← sum_filter_add_sum_filter_not univ fun i => P.core i ⊆ Λ]
  abel

variable {P Λ}

omit [DecidableEq B] in
theorem supportedOn_leftHam : SupportedOn Λ (leftHam P Λ l).total := by
  rw [leftHam, CoreHam.part_total]
  exact (SupportedOn.sum fun Z hZ => (P.H.support Z).mono (mem_filter.mp hZ).2).add
    (SupportedOn.sum fun i hi => (P.supp i).mono (mem_filter.mp hi).2)

omit [DecidableEq B] in
theorem supportedOn_rightHam (hcross : ∀ Z ∈ P.F, Z ∉ l → P.H.term Z ≠ 0 → Z ⊆ Λ ∨ Z ⊆ Λᶜ)
    (hcore : ∀ i, P.core i ⊆ Λ ∨ P.core i ⊆ Λᶜ) : SupportedOn Λᶜ (rightHam P Λ l).total := by
  rw [rightHam, CoreHam.part_total]
  refine (SupportedOn.sum fun Z hZ => ?_).add (SupportedOn.sum fun i hi => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.mp hZ
    obtain ⟨h3, h4⟩ := mem_sdiff.mp h1
    by_cases h0 : P.H.term Z = 0
    · rw [h0]; exact supportedOn_zero _
    · exact (P.H.support Z).mono ((hcross Z h3 (fun h => h4 (List.mem_toFinset.mpr h)) h0).resolve_left h2)
  · exact (P.supp i).mono ((hcore i).resolve_left (mem_filter.mp hi).2)

end Sides

/-! ### The data of a line -/

section Data
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} {B : Type*} [Fintype B] {J : Type*}

/-- **The data of a line or of a collection of lines** along the boundary of `Λ`, Sections 12.1 and 12.2. The
anchors `Z ∈ l` are the ordinary terms that cross the boundary, and `Ω Z` is the region of the restricted
evolution at `Z`. No large term crosses. The anchors lie along lines with the ends `E j`, in the sense of
`Tame`.
* `start`: the hypotheses of Lemma 17 for the evolution of the anchor `Z`, and
* `protect`: those for the evolution of all operators on `A`. The region `E₀` of this evolution is not met by
  the regions of the anchors. -/
structure LineData (P : CoreHam L q r₀ b B) (T κ : ℝ) (lm : ℕ) (Λ A : Finset (Site L))
    (l : List (Finset (Site L))) (Ω : Finset (Site L) → Finset (Site L)) (γ : Finset (Site L))
    (E : J → Finset (Site L)) (Tm s R : ℕ) (K : ℝ) : Prop where
  nodup : l.Nodup
  mem : ∀ Z ∈ l, Z ∈ P.F
  subset : ∀ Z ∈ l, Z ⊆ Ω Z
  cross : ∀ Z ∈ P.F, Z ∉ l → P.H.term Z ≠ 0 → Z ⊆ Λ ∨ Z ⊆ Λᶜ
  core : ∀ i, P.core i ⊆ Λ ∨ P.core i ⊆ Λᶜ
  tame : Tame γ E Tm s Ω (fun Z => flowConst * ‖P.H.term Z‖) l R K
  start : ∀ Z ∈ l, ∃ (S₀ : Finset (Site L)) (l₀ l₁ : ℕ), lm ≤ l₀ ∧ Z ⊆ S₀ ∧
    LineScale (lineConst r₀) b T κ l₀ #(univ : Finset (Site L)) ∧ P.IsCut (lineConst r₀) T S₀ l₀ (Ω Z) ∧
      Ω Z ⊆ P.near S₀ (min (100 * l₀) l₁) ∧
        ∀ N : List (Gate (Site L) q), TameList γ E Tm s N R K → ConeCost (P.near S₀) univ N logCost κ l₀ l₁
  protect : ∃ (E₀ : Finset (Site L)) (l₀ l₁ : ℕ), lm ≤ l₀ ∧
    LineScale (lineConst r₀) b T κ l₀ #(univ : Finset (Site L)) ∧ P.IsCut (lineConst r₀) T A l₀ E₀ ∧
      (∀ Z ∈ l, Disjoint (Ω Z) E₀) ∧
        ∀ N : List (Gate (Site L) q), TameList γ E Tm s N R K → ConeCost (P.near A) univ N logCost κ l₀ l₁

variable {P : CoreHam L q r₀ b B} {T κ : ℝ} {lm : ℕ} {Λ A Q : Finset (Site L)} {l : List (Finset (Site L))}
  {Ω : Finset (Site L) → Finset (Site L)} {γ : Finset (Site L)} {E : J → Finset (Site L)} {Tm s R : ℕ} {K : ℝ}

/-- The error of Lemma 17. -/
def lineErr (r₀ lm : ℕ) : ℝ := Real.exp (-(lineRate r₀ * lm * Real.log lm))

theorem lineErr_le {l₀ : ℕ} (h1 : 1 ≤ lm) (h : lm ≤ l₀) :
    Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) ≤ lineErr r₀ lm := by
  have hc := (lineRate_pos r₀).le
  have h2 : (1 : ℝ) ≤ lm := by exact_mod_cast h1
  have h3 : (lm : ℝ) ≤ l₀ := by exact_mod_cast h
  have h4 : Real.log lm ≤ Real.log l₀ := Real.log_le_log (by linarith) h3
  have h5 : 0 ≤ Real.log lm := Real.log_nonneg h2
  exact Real.exp_le_exp.mpr (neg_le_neg (by gcongr))

/-- **The regular form**, Eq. (249), for the line. -/
theorem LineData.errors [DecidableEq B] (h : LineData P T κ lm Λ A l Ω γ E Tm s R K) (hlm : 1 ≤ lm)
    (hT : 0 ≤ T) :
    (‖(cutPatch P h.nodup h.subset).E - 1‖ ≤
        Patchwork.errBound (∑ Z ∈ l.toFinset, ‖P.H.term Z‖) (lineErr r₀ lm) T 1 ∧
      ‖(cutPatch P h.nodup h.subset).Einv - 1‖ ≤
        Patchwork.errBound (∑ Z ∈ l.toFinset, ‖P.H.term Z‖) (lineErr r₀ lm) T 1) ∧
      ‖(cutPatch P h.nodup h.subset).Z - 1‖ ≤
        Patchwork.errBound (∑ Z ∈ l.toFinset, ‖P.H.term Z‖) (lineErr r₀ lm) T 1 := by
  set Pw := cutPatch P h.nodup h.subset with hPw
  have htame : Tame γ E Tm s Pw.Ω (fun a => flowConst * ‖Pw.k a‖) Pw.order R K :=
    (Tame.map_iff (S := Pw.Ω) (c := fun a => flowConst * ‖Pw.k a‖) (f := Sum.inl) (l := l)).mpr h.tame
  have key : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), ∀ a ∈ Pw.order, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ t, |t| ≤ T →
      ‖Pw.pull hν 1 1 a w (Pw.evoDiff a w t)‖ ≤ lineErr r₀ lm * ‖Pw.k a‖ := by
    intro ν hν a ha w hw t ht
    have hN := (htame.patchwork hν).2.2 a ha w hw
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    obtain ⟨S₀, l₀, l₁, hl₀, hZS, hs, hcut, hreg, hcost⟩ := h.start Z hZ
    have h1 := (P.part (present P l Z) fun _ => True).line_locality_term (W := univ) (E := Ω Z)
      (fun _ _ _ => subset_univ _) hs (hcost _ hN) (hcut.part (present_subset P h.mem Z)) hreg hZS w ht
    rw [Patchwork.pull, Matrix.one_mul, Matrix.mul_one, Patchwork.evoDiff, Hex_cutPatch, Hres_cutPatch,
      mul_comm (lineErr r₀ lm)]
    exact h1.trans (mul_le_mul_of_nonneg_left (lineErr_le hlm hl₀) (norm_nonneg _))
  have h1 := Pw.norm_right_error_le (X := 1) (Xi := 1) (Matrix.mul_one 1) hT (key rapid_F)
  have h2 := (Pw.norm_left_error_le (X := 1) (Xi := 1) (Matrix.mul_one 1) hT (key rapid_A)).1
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, sum_anchors_cutPatch] at h1
  rw [Matrix.one_mul, Matrix.mul_one, sum_anchors_cutPatch] at h2
  have hc : ‖(1 : Op (Site L) q)‖ * ‖(1 : Op (Site L) q)‖ ≤ 1 :=
    mul_le_one₀ norm_one_matrix_le (norm_nonneg _) norm_one_matrix_le
  have h3 := Patchwork.errBound_mono (η := lineErr r₀ lm) (T := T)
    (sum_nonneg fun Z (_ : Z ∈ l.toFinset) => norm_nonneg (P.H.term Z)) hc
  exact ⟨⟨h1.1.trans h3, h1.2.trans h3⟩, h2.trans h3⟩

/-- **The amplitude of the line**, Eq. (278): the exact roots of the two sides, a unitary near the line and
the right factor of the flow. -/
theorem LineData.cutForm [DecidableEq B] [NeZero q] (h : LineData P T κ lm Λ A l Ω γ E Tm s R K)
    (hlm : 1 ≤ lm) (hA : A ⊆ Λ) (hQ : Λ ⊆ Q) (hΩ : ∀ Z ∈ l, Ω Z ⊆ Q) :
    CutForm A Q (cutPatch P h.nodup h.subset).amp (cutPatch P h.nodup h.subset).Uampᴴ (leftHam P Λ l).total
      (rightHam P Λ l).total (cutPatch P h.nodup h.subset).Vamp (cutPatch P h.nodup h.subset).Vinv
      (flowConst * ∑ Z ∈ l.toFinset, ‖P.H.term Z‖) P.normSum (2 * lineErr r₀ lm) T := by
  set Pw := cutPatch P h.nodup h.subset with hPw
  have htame : Tame γ E Tm s Pw.Ω (fun a => flowConst * ‖Pw.k a‖) Pw.order R K :=
    (Tame.map_iff (S := Pw.Ω) (c := fun a => flowConst * ‖Pw.k a‖) (f := Sum.inl) (l := l)).mpr h.tame
  obtain ⟨E₀, l₀, l₁, hl₀, hs, hcut, hmiss, hcost⟩ := h.protect
  have sL : SupportedOn Λ (leftHam P Λ l).total := supportedOn_leftHam
  have sR : SupportedOn Λᶜ (rightHam P Λ l).total := supportedOn_rightHam h.cross h.core
  have cRL : Commute (rightHam P Λ l).total (leftHam P Λ l).total := sR.commute sL disjoint_compl_left
  have hgate : ∀ {ν : ℝ → ℂ} (hν : RapidKernel ν), ∀ g ∈ Pw.order.map (Pw.gate hν),
      ∃ Z ∈ l, g.supp ⊆ Ω Z := by
    intro ν hν g hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp ha
    exact ⟨Z, hZ, Pw.gate_supp_subset hν ha⟩
  have hAΩ : ∀ Z ∈ l, Disjoint (Ω Z) A := fun Z hZ => (hmiss Z hZ).mono_right hcut.start_subset
  exact
  { factor := by
      have h1 : gibbsRoot ((leftHam P Λ l).total + (rightHam P Λ l).total) =
          gibbsRoot (leftHam P Λ l).total * gibbsRoot (rightHam P Λ l).total := ex_add_of_commute cRL.symm _
      rw [← h1, ← K₀_cutPatch P h.nodup h.subset Λ, ← Matrix.mul_assoc]
      rfl
    unitary_U := unitary_adj Pw.Uamp_mem_unitary
    herm_L := (leftHam P Λ l).total_isHermitian
    herm_R := (rightHam P Λ l).total_isHermitian
    inv := Pw.Vamp_mul_Vinv
    supp_U := by
      rw [Pw.Uamp_conjTranspose]
      refine supportedOn_ginv fun g hg => ?_
      obtain ⟨Z, hZ, h1⟩ := hgate rapid_A g hg
      exact h1.trans (subset_sdiff.mpr ⟨hΩ Z hZ, hAΩ Z hZ⟩)
    supp_L := sL.mono hQ
    supp_R := sR.mono (compl_subset_compl.mpr hA)
    supp_G := by
      rw [Pw.Vamp_eq]
      refine supportedOn_gprod fun g hg => ?_
      obtain ⟨Z, hZ, h1⟩ := hgate rapid_F g hg
      exact h1.trans (subset_compl_iff_disjoint_right.mpr (hAΩ Z hZ))
    comm := cRL
    norm_G := by rw [← sum_anchors_cutPatch P h.nodup h.subset]; exact Pw.norm_Vamp_le
    norm_Gi := by rw [← sum_anchors_cutPatch P h.nodup h.subset]; exact Pw.norm_Vinv_le
    norm_L := CoreHam.norm_part_le ((filter_subset _ _).trans sdiff_subset)
    norm_R := CoreHam.norm_part_le ((filter_subset _ _).trans sdiff_subset)
    quiet := fun X sX hX t ht => by
      have hN := (htame.patchwork rapid_F).1
      have h1 := (leftHam P Λ l).line_locality_self (W := univ) (A := 0) (fun _ _ _ => subset_univ _) hs
        (hcost _ hN) (hcut.part ((filter_subset _ _).trans sdiff_subset)) (fun g hg => by
          obtain ⟨Z, hZ, h1⟩ := hgate rapid_F g hg
          exact (hmiss Z hZ).mono_left h1) isHermitian_zero (supportedOn_zero A) sX ht
      rw [add_zero, ← Pw.Vamp_eq, ← Pw.Vinv_eq] at h1
      refine h1.trans ?_
      have h2 := lineErr_le (r₀ := r₀) hlm hl₀
      have h3 : 0 ≤ lineErr r₀ lm := (Real.exp_pos _).le
      calc 2 * ‖X‖ * Real.exp (-(lineRate r₀ * l₀ * Real.log l₀)) ≤ 2 * 1 * lineErr r₀ lm := by gcongr
        _ = _ := by ring }

end Data

/-! ### The size of the errors -/

section Scalars

/-- **The scale** `y = s^{1/3}`. It is larger than every constant, and `e^y` is larger than every constant
times `s`. -/
theorem exists_scale (A : ℝ) (hA : 1 ≤ A) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {s : ℕ}, 0 < s → C₀ ≤ Real.log s →
    A ≤ (s : ℝ) ^ (1 / 3 : ℝ) ∧ ((s : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = s ∧
      A * s ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) := by
  refine ⟨72 * A, by linarith, fun {s} hs hC => ?_⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set w := Real.log s with hw
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hy
  have ey : y = Real.exp (w / 3) := by
    rw [hy, Real.rpow_def_of_pos hs0]; congr 1; ring
  have y3 : y ^ 3 = s := by
    rw [ey, ← Real.exp_nat_mul]
    rw [show ((3 : ℕ) : ℝ) * (w / 3) = w by push_cast; ring, hw, Real.exp_log hs0]
  have hyA : 24 * A ≤ y := by
    have h1 := Real.add_one_le_exp (w / 3)
    rw [← ey] at h1
    linarith
  have hy0 : 0 ≤ y := by linarith
  refine ⟨by linarith, y3, ?_⟩
  have h2 := Real.pow_div_factorial_le_exp y hy0 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, div_le_iff₀ (by norm_num)] at h2
  have h5 : 24 * A * y ^ 3 ≤ y ^ 4 := by
    calc 24 * A * y ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hyA (by positivity)
      _ = y ^ 4 := by ring
  rw [← y3]
  linarith

theorem log_400_le : Real.log 400 ≤ 7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_gt_d9
  rw [h1]
  calc (400 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 7

/-- The error of Lemma 17 is at most `exp (-10 s)`. -/
theorem exists_lineErr_le (r₀ : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {s lm : ℕ}, C₀ ≤ Real.log s → s ≤ 400 * lm →
    1 ≤ lm ∧ lineErr r₀ lm ≤ Real.exp (-(10 * s)) := by
  have hc := lineRate_pos r₀
  refine ⟨7 + 4000 / lineRate r₀, by have : 0 ≤ 4000 / lineRate r₀ := by positivity
                                     linarith, fun {s lm} hC h => ?_⟩
  have hd : 0 ≤ 4000 / lineRate r₀ := by positivity
  have hs0 : (0 : ℝ) < s := by
    by_contra h1
    have h2 : (s : ℝ) = 0 := le_antisymm (not_lt.mp h1) (Nat.cast_nonneg s)
    rw [h2, Real.log_zero] at hC
    linarith
  have h1 : (s : ℝ) ≤ 400 * lm := by exact_mod_cast h
  have hlm0 : (0 : ℝ) < lm := by linarith
  have hlm : 1 ≤ lm := by exact_mod_cast (Nat.cast_pos.mp hlm0)
  refine ⟨hlm, Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
  have h2 : Real.log s ≤ Real.log 400 + Real.log lm := by
    rw [← Real.log_mul (by norm_num) hlm0.ne']
    exact Real.log_le_log hs0 h1
  have h3 := log_400_le
  have h4 : 4000 / lineRate r₀ ≤ Real.log lm := by linarith
  have h5 : 4000 ≤ lineRate r₀ * Real.log lm := by rwa [div_le_iff₀ hc, mul_comm] at h4
  calc (10 : ℝ) * s ≤ 4000 * lm := by linarith
    _ ≤ lineRate r₀ * Real.log lm * lm := mul_le_mul_of_nonneg_right h5 hlm0.le
    _ = _ := by ring

/-- The errors of the regular form. -/
theorem errBound_line_le {f S η T y s : ℝ} (hf : f = flowConst) (hS0 : 0 ≤ S) (hS : S ≤ Real.exp y)
    (hη : η ≤ Real.exp (-(10 * s))) (hη0 : 0 ≤ η) (hy : 1 ≤ y) (hys : y ≤ s) (hT : 4 * y ≤ T)
    (hA : 10 * f + 50 * s + 3 * f ≤ Real.exp y) :
    Patchwork.errBound S η T 1 ≤ 2 * Real.exp (-(8 * s)) := by
  have hf0 : 0 ≤ f := by rw [hf]; exact flowConst_nonneg
  have he : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
  have h1 : 2 * f * S - 1 / 5 * Real.exp T ≤ -(10 * s) := by
    have h2 : Real.exp y * Real.exp y ≤ Real.exp T := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (10 * f + 50 * s) * 1 ≤ Real.exp y * Real.exp y := by nlinarith
    have h4 : (10 * f + 50 * s) * Real.exp y ≤ Real.exp y * Real.exp y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h5 : 2 * f * S ≤ 2 * f * Real.exp y := mul_le_mul_of_nonneg_left hS (by linarith)
    have h6 : 50 * s ≤ 50 * s * Real.exp y := le_mul_of_one_le_right (by linarith) he
    nlinarith
  have h2 := Real.exp_le_exp.mpr h1
  set x := f * (η + 2 * 1 * Real.exp (2 * f * S - 1 / 5 * Real.exp T)) * S with hx
  have hx1 : x ≤ Real.exp (-(8 * s)) := by
    have h3 : η + 2 * 1 * Real.exp (2 * f * S - 1 / 5 * Real.exp T) ≤ 3 * Real.exp (-(10 * s)) := by linarith
    calc x ≤ f * (3 * Real.exp (-(10 * s))) * Real.exp y :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hf0) hS hS0 (by positivity)
      _ = (3 * f) * Real.exp y * Real.exp (-(10 * s)) := by ring
      _ ≤ Real.exp y * Real.exp y * Real.exp (-(10 * s)) := by gcongr; linarith
      _ = Real.exp (y + y + -(10 * s)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 := hx1.trans (Real.exp_le_one_iff.mpr (by linarith))
  have h3 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at h3
  have h4 := (le_abs_self _).trans h3
  rw [Patchwork.errBound, ← hf]
  change Real.exp x - 1 ≤ _
  linarith

/-- The error of the isometry. -/
theorem cutErr_line_le {f Λ T y s r : ℝ} (hf0 : 0 ≤ f) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ f * Real.exp y) (hr : 0 ≤ r)
    (hy : 1 ≤ y) (hys : (r + 4) * y ≤ s) (hT : T = (r + 4) * y)
    (hA : 4 * f + 18 * s + 2 * s + 6 ≤ Real.exp y) (hA' : 4 * polarConst * (2 + 4 * f) ≤ Real.exp y) :
    2 * cutErr Λ (Real.exp (-(9 * s))) T (2 * Λ + 9 * s + y + 3) ≤ Real.exp (-((r + 2) * y)) := by
  have hpC := polarConst_pos
  have hys' : y ≤ s := by nlinarith
  have he : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
  set u := Real.exp (-((r + 3) * y)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  -- the first term
  have b1 : 2 * Real.exp (-(9 * s)) * (2 * Λ + 9 * s + y + 3) ≤ u := by
    have h1 : 2 * (2 * Λ + 9 * s + y + 3) ≤ Real.exp y * Real.exp y := by
      have h2 : 4 * Λ ≤ 4 * f * Real.exp y := by linarith
      have h3 : 18 * s + 2 * s + 6 ≤ (18 * s + 2 * s + 6) * Real.exp y :=
        le_mul_of_one_le_right (by linarith) he
      have h4 : (4 * f + 18 * s + 2 * s + 6) * Real.exp y ≤ Real.exp y * Real.exp y :=
        mul_le_mul_of_nonneg_right hA (by linarith)
      nlinarith
    calc 2 * Real.exp (-(9 * s)) * (2 * Λ + 9 * s + y + 3) =
          2 * (2 * Λ + 9 * s + y + 3) * Real.exp (-(9 * s)) := by ring
      _ ≤ Real.exp y * Real.exp y * Real.exp (-(9 * s)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (y + y + -(9 * s)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ u := Real.exp_le_exp.mpr (by nlinarith)
  have b2 : 2 * Λ / Real.cosh T ≤ 4 * f * u := by
    have h1 : Real.exp T / 2 ≤ Real.cosh T := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
    have h2 : 0 < Real.exp T / 2 := by positivity
    calc 2 * Λ / Real.cosh T ≤ 2 * Λ / (Real.exp T / 2) := div_le_div_of_nonneg_left (by linarith) h2 h1
      _ = 4 * Λ * Real.exp (-T) := by rw [Real.exp_neg]; field_simp; ring
      _ ≤ 4 * (f * Real.exp y) * Real.exp (-T) := by gcongr
      _ = 4 * f * Real.exp (y + -T) := by rw [Real.exp_add]; ring
      _ = 4 * f * u := by rw [hT, hu]; congr 2; ring
  have b3 : Real.exp (-T) ≤ u := Real.exp_le_exp.mpr (by rw [hT]; nlinarith)
  calc 2 * cutErr Λ (Real.exp (-(9 * s))) T (2 * Λ + 9 * s + y + 3)
      = 4 * polarConst * (2 * Real.exp (-(9 * s)) * (2 * Λ + 9 * s + y + 3) + 2 * Λ / Real.cosh T +
          Real.exp (-T)) := by rw [cutErr]; ring
    _ ≤ 4 * polarConst * (u + 4 * f * u + u) := by gcongr
    _ = 4 * polarConst * (2 + 4 * f) * u := by ring
    _ ≤ Real.exp y * u := mul_le_mul_of_nonneg_right hA' hu0.le
    _ = _ := by rw [hu, ← Real.exp_add]; congr 1; ring

end Scalars

section Recovery

theorem CutForm.mono_quiet {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} {A Q : Finset W}
    {M U KL KR G Gi : Op W q} {Λ Λ' a a' δ δ' T : ℝ} (h : CutForm A Q M U KL KR G Gi Λ a δ T) (hΛ : Λ ≤ Λ')
    (ha : a ≤ a') (hδ : δ ≤ δ') : CutForm A Q M U KL KR G Gi Λ' a' δ' T :=
  { h with
    norm_G := h.norm_G.trans (Real.exp_le_exp.mpr hΛ)
    norm_Gi := h.norm_Gi.trans (Real.exp_le_exp.mpr hΛ)
    norm_L := h.norm_L.trans ha
    norm_R := h.norm_R.trans ha
    quiet := fun P sP nP t ht => (h.quiet P sP nP t ht).trans hδ }

/-- The localized isometry for the amplitude of a cut. The set `A'` can contain further registers of the
memory on which the density is trivial. -/
theorem CutForm.exists_isometry {W : Type} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {A A' Q : Finset W}
    {M U KL KR G Gi : Op W q} {Λ T f y s r : ℝ}
    (h : CutForm A Q M U KL KR G Gi Λ (Real.exp y) (Real.exp (-(9 * s))) T) (hAQ : A ⊆ Q) (hf0 : 0 ≤ f)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ f * Real.exp y) (hr : 0 ≤ r) (hy : 1 ≤ y) (hys : (r + 4) * y ≤ s)
    (hT : T = (r + 4) * y) (hA : 4 * f + 18 * s + 2 * s + 6 ≤ Real.exp y)
    (hA' : 4 * polarConst * (2 + 4 * f) ≤ Real.exp y) {τ : Op W q} (hτp : τ.PosDef)
    (hτ : τ = (((M * Mᴴ).trace.re⁻¹ : ℝ) : ℂ) • (M * Mᴴ)) (hA'Q : A' ⊆ Q)
    (hs : SupportedOn A'ᶜ (expect A (emissionOp Q τ))) :
    ∃ V : EmissionMap q Q (Q \ A'), Vᴴ * V = 1 ∧
        ‖memo Q (emissionOp Q τ) - idOn sdiff_subset V‖ ≤ Real.exp (-((r + 2) * y)) := by
  have hs1 : 1 ≤ s := by nlinarith
  have he : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
  have hbound := cutErr_line_le hf0 hΛ0 hΛ hr hy hys hT hA hA'
  set L₀ := 2 * Λ + 9 * s + y + 3 with hL₀
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  have hT4 : 4 * Λ ≤ Real.cosh T := by
    have h1 : Real.exp T / 2 ≤ Real.cosh T := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
    have h2 : Real.exp y * (Real.exp y * Real.exp y) ≤ Real.exp T := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [hT]
      nlinarith
    have h3 : 8 * f ≤ Real.exp y * Real.exp y := by nlinarith
    have h4 : Real.exp y * (8 * f) ≤ Real.exp T := (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h2
    linarith
  have hL' : 4 * Real.exp (2 * Λ) * (2 * Real.exp y) ≤ 2 * Real.exp (-(9 * s)) * Real.exp L₀ := by
    have h1 : Real.exp (-(9 * s)) * Real.exp L₀ = Real.exp (2 * Λ) * Real.exp y * Real.exp 3 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hL₀]; ring
    have h2 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
    calc 4 * Real.exp (2 * Λ) * (2 * Real.exp y) = 2 * (Real.exp (2 * Λ) * Real.exp y * 4) := by ring
      _ ≤ 2 * (Real.exp (2 * Λ) * Real.exp y * Real.exp 3) := by gcongr
      _ = _ := by rw [← h1]; ring
  have hcomm : ∀ X ∈ unitary (Op W q), SupportedOn A X →
      ‖memo Q (emissionOp Q τ * X - X * emissionOp Q τ)‖ ≤ cutErr Λ (Real.exp (-(9 * s))) T L₀ :=
    fun X hX sX => h.comm_le hAQ hT1 hΛ0 hT4 (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))
      (by rw [hL₀]; linarith) hL' hτp hτ hX sX
  have hlt : Real.exp (-((r + 2) * y)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  obtain ⟨V, hV, h1⟩ := exists_isometry_of_comm hAQ hA'Q (emission_op_isometry hτp Q) hs (by linarith) hcomm
  exact ⟨V, hV, h1.trans hbound⟩

/-- **The reference density of a line**: the first part of Lemma 19 for the data `LineData`. The isometry has
the form of `memo`, see `emission_eq_memo`. If all terms lie in a set `X`, the density is trivial off `X`, and
the isometry is close to an isometry that acts identically on all sites of `A' ⊆ A ∪ Xᶜ`. For the first
reading take `X = univ` and `A' = A`. -/
theorem exists_recovery_of_line (r₀ : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b κ : ℝ} {B : Type*} [Fintype B] {J : Type*}
      {P : CoreHam L q r₀ b B} {lm s : ℕ} {Λ A Q : Finset (Site L)} {l : List (Finset (Site L))}
      {Ω : Finset (Site L) → Finset (Site L)} {γ : Finset (Site L)} {E : J → Finset (Site L)} {Tm s' R : ℕ}
      {K : ℝ}, C₀ ≤ Real.log s → s ≤ 400 * lm →
      LineData P ((r + 4) * (s : ℝ) ^ (1 / 3 : ℝ)) κ lm Λ A l Ω γ E Tm s' R K → A ⊆ Λ → Λ ⊆ Q →
      (∀ Z ∈ l, Ω Z ⊆ Q) → P.normSum ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      ∃ (τ : Op (Site L) q) (hτ : τ.PosDef), τ.trace = 1 ∧
        ‖hermFn hτ.1 Real.log + P.total + (Reg.pressure P.total : ℂ) • 1‖ ≤ Real.exp (-s) ∧
        ∀ X A' : Finset (Site L), (∀ Z ∈ P.F, P.H.term Z ≠ 0 → Z ⊆ X) → (∀ i, P.big i ≠ 0 → P.core i ⊆ X) →
          A' ⊆ Q → A' ⊆ A ∪ Xᶜ → SupportedOn X τ ∧
          ∃ V : EmissionMap q Q (Q \ A'), Vᴴ * V = 1 ∧
              ‖memo Q (emissionOp Q τ) - idOn sdiff_subset V‖ ≤
                Real.exp (-((r + 2) * (s : ℝ) ^ (1 / 3 : ℝ))) := by
  set f := flowConst with hf
  have hf0 : 0 ≤ f := flowConst_nonneg
  have hpC := polarConst_pos
  set A₀ : ℝ := 1 + (r + 4) + (17 * f + 80) + 4 * polarConst * (2 + 4 * f) with hA₀
  have hp2 : 0 ≤ 4 * polarConst * (2 + 4 * f) := by positivity
  obtain ⟨C₁, hC₁, k₁⟩ := exists_scale A₀ (by linarith)
  obtain ⟨C₂, hC₂, k₂⟩ := exists_lineErr_le r₀
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro L q _ _ b κ B _ J P lm s Λ A Q l Ω γ E Tm s' R K hC hlm h hA hQ hΩ hsize
  classical
  obtain ⟨hlm1, hη⟩ := k₂ (by linarith : C₂ ≤ Real.log s) hlm
  have hs0 : 0 < s := by
    by_contra h1
    have h2 : s = 0 := by omega
    rw [h2, Nat.cast_zero, Real.log_zero] at hC
    linarith
  obtain ⟨hy, y3, hys⟩ := k₁ hs0 (by linarith)
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hydef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs0
  have hy1 : 1 ≤ y := by linarith
  have hrys : (r + 4) * y ≤ s := by
    have h1 : (r + 4) ≤ y := by linarith
    have h2 : y * y ≤ y ^ 3 := by nlinarith [mul_nonneg (mul_self_nonneg y) (by linarith : (0 : ℝ) ≤ y - 1)]
    rw [← y3]
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
  have hyle : y ≤ s := by nlinarith
  have he : A₀ * s ≤ Real.exp y := hys
  have he1 : 17 * f + 80 * s ≤ Real.exp y := by
    refine le_trans ?_ he
    have h1 : (17 * f + 80) * s ≤ A₀ * s := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 17 * f ≤ 17 * f * s := le_mul_of_one_le_right (by linarith) hs1
    linarith
  have he2 : 4 * polarConst * (2 + 4 * f) ≤ Real.exp y := by
    refine le_trans ?_ he
    have h1 : 4 * polarConst * (2 + 4 * f) * s ≤ A₀ * s :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact (le_mul_of_one_le_right hp2 hs1).trans h1
  -- the total strength of the anchors
  set S := ∑ Z ∈ l.toFinset, ‖P.H.term Z‖ with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hSs : S ≤ P.normSum := by
    rw [CoreHam.normSum]
    exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg
      (fun Z hZ => h.mem Z (List.mem_toFinset.mp hZ)) fun _ _ _ => norm_nonneg _)
        (sum_nonneg fun _ _ => norm_nonneg _)
  have hSy : S ≤ Real.exp y := hSs.trans hsize
  have hη0 : 0 ≤ lineErr r₀ lm := (Real.exp_pos _).le
  -- the amplitude
  have hT0 : 0 ≤ (r + 4) * y := by positivity
  obtain ⟨⟨b1, b2⟩, b3⟩ := h.errors hlm1 hT0
  set Pw := cutPatch P h.nodup h.subset with hPw
  have hcf := h.cutForm (q := q) hlm1 hA hQ hΩ
  rw [← hPw] at hcf
  set e := Patchwork.errBound S (lineErr r₀ lm) ((r + 4) * y) 1 with hedef
  have hele : e ≤ 2 * Real.exp (-(8 * s)) := errBound_line_le hf hS0 hSy hη hη0 hy1 hyle
    (by nlinarith) (by linarith)
  have he0 : 0 ≤ e := (norm_nonneg _).trans b1
  obtain ⟨Mi, hMi⟩ := hcf.exists_inv
  set M := Pw.amp with hM
  obtain ⟨ht, htr⟩ := trace_gram_pos hMi
  have hτp : ((((M * Mᴴ).trace.re⁻¹ : ℝ) : ℂ) • (M * Mᴴ)).PosDef :=
    posDef_smul_real (posDef_gram hMi) (inv_pos.mpr ht)
  refine ⟨_, hτp, ?_, ?_, fun X A' hX hX' hA'Q hA'X => ?_⟩
  · -- the trace
    rw [trace_smul, smul_eq_mul, ← htr, Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
      Complex.ofReal_one]
  · -- the logarithm
    have hA1 : M = Pw.Z * gibbsRoot P.total * Pw.E := by
      rw [hM, Pw.amp_eq, hPw, K_cutPatch P h.nodup h.subset h.mem]
    have hEi : Pw.E * Pw.Einv = 1 := Pw.E_mul_Einv
    have hone : ‖(1 : Op (Site L) q)‖ ≤ 1 := norm_one_matrix_le
    have nE : ∀ {X : Op (Site L) q}, ‖X - 1‖ ≤ e → ‖X‖ ≤ Real.exp e := fun {X} hX => by
      have h1 : ‖X‖ ≤ ‖X - 1‖ + ‖(1 : Op (Site L) q)‖ := by
        have := norm_add_le (X - 1) 1
        rwa [sub_add_cancel] at this
      have h2 := Real.add_one_le_exp e
      linarith
    have k3 := norm_log_density_le P.total_isHermitian hA1 Pw.Z_mem_unitary hEi he0 (nE b1) (nE b2) b3
      rfl hτp.1
    refine k3.trans ?_
    have h1 : ‖P.total‖ ≤ Real.exp y := by
      refine le_trans ?_ hsize
      rw [CoreHam.total, CoreHam.normSum]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    have h2 : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
    have h3 : 8 + 4 * Real.exp y ≤ Real.exp (7 * s) := by
      have h4 : Real.exp y * Real.exp y ≤ Real.exp (7 * s) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      nlinarith
    calc 4 * e + 2 * e * ‖P.total‖ ≤ 4 * e + 2 * e * Real.exp y := by gcongr
      _ = e * (4 + 2 * Real.exp y) := by ring
      _ ≤ 2 * Real.exp (-(8 * s)) * (4 + 2 * Real.exp y) := mul_le_mul_of_nonneg_right hele (by linarith)
      _ = (8 + 4 * Real.exp y) * Real.exp (-(8 * s)) := by ring
      _ ≤ Real.exp (7 * s) * Real.exp (-(8 * s)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
  -- the support
  have hsupp : SupportedOn X ((((M * Mᴴ).trace.re⁻¹ : ℝ) : ℂ) • (M * Mᴴ)) := by
    have h1 : ∀ c ∈ Pw.atoms, Pw.k c ≠ 0 → Pw.S c ⊆ X := by
      intro c hc h0
      cases c with
      | inl Z =>
        refine hX Z ?_ h0
        rcases Schedule.mem_atoms.mp hc with h2 | h2
        · exact (mem_sdiff.mp (inl_mem_disjSum.mp h2)).1
        · obtain ⟨Z', hZ', h3⟩ := List.mem_map.mp h2
          exact Sum.inl_injective h3 ▸ h.mem Z' hZ'
      | inr i => exact hX' i h0
    obtain ⟨s1, s2, -⟩ := Patchwork.supportedOn_factors h1
    have s3 : SupportedOn X Pw.S₀ := by
      have h2 : SupportedOn X (∑ c ∈ Pw.root, Pw.k c) := SupportedOn.sum fun c hc => by
        by_cases h0 : Pw.k c = 0
        · have h2 : Pw.k c = (0 : Op (Site L) q) := h0
          rw [h2]; exact supportedOn_zero X
        · exact (Pw.k.supp c).mono (h1 c (Schedule.mem_atoms_of_mem_root hc) h0)
      exact (h2.smul _).exp
    have s4 : SupportedOn X M := (s1.conjTranspose.mul s3).mul s2
    exact (s4.mul s4.conjTranspose).smul _
  refine ⟨hsupp, ?_⟩
  -- the isometry
  have hδ : 2 * lineErr r₀ lm ≤ Real.exp (-(9 * s)) := by
    have h1 : (2 : ℝ) ≤ Real.exp s := by have := Real.add_one_le_exp (s : ℝ); linarith
    calc 2 * lineErr r₀ lm ≤ Real.exp s * Real.exp (-(10 * s)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h1 := hcf.mono_quiet le_rfl hsize hδ
  refine h1.exists_isometry (hA.trans hQ) hf0 (by positivity) (mul_le_mul_of_nonneg_left hSy hf0) hr hy1 hrys
    rfl (by linarith) he2 hτp rfl hA'Q (((supportedOn_emissionOp hτp hsupp Q).expect A).mono fun x hx => ?_)
  obtain ⟨h2, h3⟩ := mem_sdiff.mp hx
  rw [mem_compl]
  intro h4
  rcases mem_union.mp (hA'X h4) with h5 | h5
  · exact h3 h5
  · exact mem_compl.mp h5 h2

end Recovery

section Parameters

/-- The relations between the parameters of Lemma 17 for a start of size at least `s / 400`. -/
theorem exists_lineScale (r₀ : ℕ) {κ₁ r : ℝ} (hκ : 0 ≤ κ₁) (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b : ℝ} {s l₀ v : ℕ}, 0 ≤ b → 0 < s → C₀ * (1 + b) ≤ Real.log s → s ≤ 400 * l₀ →
      (v : ℝ) ≤ Real.exp ((s : ℝ) ^ (1 / 3 : ℝ)) →
      LineScale (lineConst r₀) b ((r + 4) * (s : ℝ) ^ (1 / 3 : ℝ)) (κ₁ * b) l₀ v := by
  set C := lineConst r₀ with hC
  have hC0 : 0 < C := lineConst_pos r₀
  obtain ⟨C₁, hC₁, k₁⟩ := exists_scale (800 : ℝ) (by norm_num)
  set D := 90 * (C * (r + 4)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C₁ + D + 7 + C * (1 + κ₁), by have := mul_pos hC0 (by linarith : 0 < 1 + κ₁); linarith, ?_⟩
  intro b s l₀ v hb hs hlog hl hv
  have hCκ : 0 < C * (1 + κ₁) := mul_pos hC0 (by linarith)
  have hb1 : 1 ≤ 1 + b := by linarith
  have hlog1 : C₁ + D + 7 + C * (1 + κ₁) ≤ Real.log s := by
    refine le_trans ?_ hlog
    exact le_mul_of_one_le_right (by linarith) hb1
  obtain ⟨hy, y3, -⟩ := k₁ hs (by linarith)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set w := Real.log s with hw
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hydef
  have ey : y = Real.exp (w / 3) := by
    rw [hydef, Real.rpow_def_of_pos hs0]; congr 1; ring
  have hl' : (s : ℝ) ≤ 400 * l₀ := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l₀ := by linarith
  have hw0 : 0 ≤ w := by linarith
  -- the time
  have ht : (C * (1 + b) * ((r + 4) * y)) ^ 2 ≤ l₀ := by
    have h1 : 90 * (C * (r + 4)) * (1 + b) ≤ w := by
      refine le_trans ?_ hlog
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ w / 3)
    rw [← ey] at h2
    have h3 : (C * (r + 4) * (1 + b)) ^ 2 * 400 ≤ y := by
      have h4 : 0 ≤ C * (r + 4) * (1 + b) := by positivity
      have h5 : C * (r + 4) * (1 + b) ≤ w / 90 := by linarith
      have h6 := pow_le_pow_left₀ h4 h5 2
      nlinarith
    have h4 : 400 * (C * (1 + b) * ((r + 4) * y)) ^ 2 ≤ y ^ 3 := by
      calc 400 * (C * (1 + b) * ((r + 4) * y)) ^ 2 = (C * (r + 4) * (1 + b)) ^ 2 * 400 * y ^ 2 := by ring
        _ ≤ y * y ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = y ^ 3 := by ring
    rw [y3] at h4
    linarith
  -- the size of the start
  have hlogl : w ≤ 7 + Real.log l₀ := by
    have h1 : w ≤ Real.log 400 + Real.log l₀ := by
      rw [← Real.log_mul (by norm_num) hl0.ne']
      exact Real.log_le_log hs0 hl'
    have h2 := log_400_le
    linarith
  refine ⟨by nlinarith, mul_nonneg hκ hb, ht, ?_, ?_⟩
  · have h1 : C * (1 + κ₁ * b) ≤ C * (1 + κ₁) * (1 + b) := by
      have h2 : 1 + κ₁ * b ≤ (1 + κ₁) * (1 + b) := by nlinarith [mul_nonneg hκ hb]
      calc C * (1 + κ₁ * b) ≤ C * ((1 + κ₁) * (1 + b)) := mul_le_mul_of_nonneg_left h2 hC0.le
        _ = _ := by ring
    have h2 : (C * (1 + κ₁) + 7) * (1 + b) ≤ w :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hlog
    nlinarith
  · have h1 : ((v : ℝ) + 2) ≤ Real.exp (y + 2) := by
      have h2 : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
      rw [Real.exp_add]
      nlinarith
    have h2 : Real.log ((v : ℝ) + 2) ≤ y + 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]; exact h1
    refine h2.trans ?_
    have h3 : 400 * (y + 2) ≤ y ^ 3 := by
      have h4 : 800 * 800 ≤ y * y := mul_le_mul hy hy (by norm_num) (by linarith)
      have h5 : y * (800 * 800) ≤ y * (y * y) := mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 : y ^ 3 = y * (y * y) := by ring
      rw [h6]
      linarith
    rw [y3] at h3
    linarith

/-- There are enough walls. -/
theorem exists_walls_enough (r₀ h : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {b g : ℝ} {s k : ℕ}, 0 ≤ b → 0 < s → C₀ * (1 + b) ≤ Real.log s → 0 ≤ g → g ≤ h * (1 + b) * s →
      s ^ 3 ≤ k → lineConst r₀ * (1 + g) * ((r + 4) * (s : ℝ) ^ (1 / 3 : ℝ)) * (h * s : ℕ) ≤ k := by
  set C := lineConst r₀ with hC
  have hC0 : 0 < C := lineConst_pos r₀
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  set D := C * (1 + h) * (r + 4) * h with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨C₁, hC₁, k₁⟩ := exists_scale (1 + D) (by linarith)
  refine ⟨C₁ + 3, by linarith, ?_⟩
  intro b g s k hb hs hlog hg hgs hk
  have hb1 : 1 ≤ 1 + b := by linarith
  have hlog1 : C₁ + 3 ≤ Real.log s := le_trans (le_mul_of_one_le_right (by linarith) hb1) hlog
  obtain ⟨hy, y3, -⟩ := k₁ hs (by linarith)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set w := Real.log s with hw
  set y := (s : ℝ) ^ (1 / 3 : ℝ) with hydef
  have ey : y = Real.exp (w / 3) := by
    rw [hydef, Real.rpow_def_of_pos hs0]; congr 1; ring
  have hby : 1 + b ≤ y := by
    have h1 := Real.add_one_le_exp (w / 3)
    rw [← ey] at h1
    have h2 : 3 * (1 + b) ≤ w := (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hlog
    linarith
  have hy0 : 0 ≤ y := by linarith
  have h1 : 1 + g ≤ (1 + h) * (1 + b) * s := by nlinarith [mul_nonneg hh hb, mul_nonneg hb hs0.le]
  have hk' : (s : ℝ) ^ 3 ≤ k := by exact_mod_cast hk
  refine le_trans ?_ hk'
  push_cast
  calc C * (1 + g) * ((r + 4) * y) * (h * s)
      ≤ C * ((1 + h) * (1 + b) * s) * ((r + 4) * y) * (h * s) := by gcongr
    _ = D * (1 + b) * y * s ^ 2 := by rw [hD]; ring
    _ ≤ y * y * y * s ^ 2 := by gcongr; linarith
    _ = y ^ 3 * s ^ 2 := by ring
    _ = s ^ 3 := by rw [y3]; ring

end Parameters

end BufferRecovery
end GibbsDepth
