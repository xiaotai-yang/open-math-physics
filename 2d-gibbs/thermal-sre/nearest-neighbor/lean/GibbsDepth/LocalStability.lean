import GibbsDepth.Twirl
import GibbsDepth.Polymers

/-!
# Lemma 24: stability under local perturbations (Section 17.3, Eqs. (410)-(417))

`noiseK t z` are the random one-site matrices of Eq. (411), `noiseAll t z` their products over the
sites, and `noiseMap t` is the average `E` of the congruence maps `X ↦ K_z X K_zᴴ`. The map `E` is
unital, trace preserving and a contraction. Lemma 24 says that `E` keeps a positive decomposition into
these congruence maps after composition on both sides with weak local perturbations `id + Λ`.

* `norm_noiseK_sub_one_le`, `isUnit_noiseK`: the matrices and their inverses are close to the identity.
* `LocalMap.exists_weyl`: the expansion of a local map in Weyl operators, Eq. (413).
* `LocalStability.exists_blend`: real coordinates of a local map, at most `(C t⁻²)^|R|`, Eq. (414).
* `LocalStability.prod_eq_blend_polymerSum`: the coefficients are the polymer sums of Lemma 3.
* `local_stability`, `exists_local_stability`: **Lemma 24**.
* `sum_noiseMap_symm`, `noise_cancellation`, `noise_cancellation_congruence`: Eqs. (416)-(417).
* `noise_restored`: the cancellation in the proof of Lemma 25, for the noise of Eq. (418).
* `noiseAll_eq_prod`, `norm_noiseOn_sub_one_le`, `exists_inv_noiseOn`: grouping the sites of `K_z`.

Superoperators are linear maps on `Op V q`. Ordered products of them are products in `Module.End`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The random one-site matrices of Eq. (411) -/

section OneSite
variable {q : ℕ} [NeZero q]

/-- The labels of the `q² - 1` one-site Weyl operators other than the identity. -/
abbrev WeylLabel (q : ℕ) [NeZero q] := {p : Fin q × Fin q // p ≠ 0}

/-- The vectors `z` of length `q² - 1` with at most two nonzero entries, each in `{1, -1, i, -i}`. -/
def noiseVectors (q : ℕ) [NeZero q] : Finset (WeylLabel q → ℂ) :=
  {z ∈ Fintype.piFinset fun _ => {0, 1, -1, Complex.I, -Complex.I} | #{j | z j ≠ 0} ≤ 2}

/-- The index type `ζ` of the random one-site matrices. -/
abbrev NoiseIndex (q : ℕ) [NeZero q] := {z // z ∈ noiseVectors q}

/-- The mean `E ‖z‖²` over the uniform distribution on `noiseVectors q`. -/
def noiseEnergy (q : ℕ) [NeZero q] : ℝ :=
  (Fintype.card (NoiseIndex q) : ℝ)⁻¹ * ∑ z : NoiseIndex q, ∑ j, ‖z.1 j‖ ^ 2

/-- **Eq. (411).** `K_z = (1 + t ∑_{j > 0} z_j U_j) / √(1 + t² E ‖z‖²)`. -/
def noiseK (t : ℝ) (z : NoiseIndex q) : Matrix (Fin q) (Fin q) ℂ :=
  ((√(1 + t ^ 2 * noiseEnergy q))⁻¹ : ℂ) • (1 + (t : ℂ) • ∑ j, z.1 j • siteWeyl j.1)

namespace LocalStability

theorem siteWeyl_zero : siteWeyl (0 : Fin q × Fin q) = 1 := by
  ext k l
  simp [siteWeyl_apply, one_apply]

theorem mem_noiseVectors {z : WeylLabel q → ℂ} : z ∈ noiseVectors q ↔
    (∀ j, z j = 0 ∨ z j = 1 ∨ z j = -1 ∨ z j = Complex.I ∨ z j = -Complex.I) ∧
      #{j | z j ≠ 0} ≤ 2 := by
  simp [noiseVectors, Fintype.mem_piFinset]

theorem zero_mem_noiseVectors : (0 : WeylLabel q → ℂ) ∈ noiseVectors q :=
  mem_noiseVectors.mpr ⟨fun _ => Or.inl rfl, by simp⟩

instance : Nonempty (NoiseIndex q) := ⟨⟨0, zero_mem_noiseVectors⟩⟩

theorem norm_entry_le (z : NoiseIndex q) (j : WeylLabel q) : ‖z.1 j‖ ≤ if z.1 j ≠ 0 then 1 else 0 := by
  rcases (mem_noiseVectors.mp z.2).1 j with h | h | h | h | h <;> simp [h]

theorem sum_norm_entry_le (z : NoiseIndex q) : ∑ j, ‖z.1 j‖ ≤ 2 := by
  refine (sum_le_sum fun j _ => norm_entry_le z j).trans ?_
  rw [sum_boole]
  exact_mod_cast (mem_noiseVectors.mp z.2).2

theorem sum_norm_sq_entry_le (z : NoiseIndex q) : ∑ j, ‖z.1 j‖ ^ 2 ≤ 2 := by
  refine (sum_le_sum fun j _ => ?_).trans (sum_norm_entry_le z)
  have h1 : ‖z.1 j‖ ≤ 1 := (norm_entry_le z j).trans (by split_ifs <;> norm_num)
  nlinarith [norm_nonneg (z.1 j)]

theorem noiseEnergy_nonneg : 0 ≤ noiseEnergy q := by unfold noiseEnergy; positivity

theorem noiseEnergy_le_two : noiseEnergy q ≤ 2 := by
  have hc : (0 : ℝ) < Fintype.card (NoiseIndex q) := by exact_mod_cast Fintype.card_pos
  rw [noiseEnergy, inv_mul_le_iff₀ hc]
  refine (sum_le_card_nsmul _ _ _ fun z _ => sum_norm_sq_entry_le z).trans_eq ?_
  rw [card_univ, nsmul_eq_mul]

/-- The normalization `r = 1 + t² E ‖z‖²`. -/
def norma (q : ℕ) [NeZero q] (t : ℝ) : ℝ := 1 + t ^ 2 * noiseEnergy q

theorem one_le_norma (t : ℝ) : 1 ≤ norma q t := by
  have := mul_nonneg (sq_nonneg t) (noiseEnergy_nonneg (q := q))
  unfold norma; linarith

theorem norma_pos (t : ℝ) : 0 < norma q t := one_pos.trans_le (one_le_norma t)

theorem norma_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : norma q t ≤ 3 := by
  have h2 : t ^ 2 ≤ 1 := by nlinarith
  have := mul_le_mul h2 (noiseEnergy_le_two (q := q)) noiseEnergy_nonneg zero_le_one
  unfold norma; linarith

theorem norm_siteWeyl_le (p : Fin q × Fin q) : ‖siteWeyl p‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (siteWeyl_mem_unitary p)).le

end LocalStability

open LocalStability

/-- The one-site matrices are within `3 t` of the identity. -/
theorem norm_noiseK_sub_one_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (z : NoiseIndex q) :
    ‖noiseK t z - 1‖ ≤ 3 * t := by
  set B : Matrix (Fin q) (Fin q) ℂ := ∑ j, z.1 j • siteWeyl j.1 with hB
  have hB2 : ‖B‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans (sum_norm_entry_le z))
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_siteWeyl_le _)
  set s := √(norma q t) with hs
  have hr := one_le_norma (q := q) t
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hr
  have hs0 : 0 < s := by linarith
  have hss : s * s = norma q t := Real.mul_self_sqrt (by linarith)
  have hs2 : 1 - s⁻¹ ≤ t := by
    have h3 : norma q t ≤ 1 + 2 * t := by
      have := mul_le_mul_of_nonneg_left (noiseEnergy_le_two (q := q)) (sq_nonneg t)
      unfold norma; nlinarith
    have h4 : s - 1 ≤ t := by nlinarith
    have h5 : 1 - s⁻¹ = (s - 1) * s⁻¹ := by field_simp
    rw [h5]
    exact (mul_le_of_le_one_right (by linarith) (inv_le_one_of_one_le₀ hs1)).trans h4
  have hs3 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have e : noiseK t z - 1 = ((s⁻¹ - 1 : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) +
      ((s⁻¹ * t : ℝ) : ℂ) • B := by
    change ((s : ℂ)⁻¹) • (1 + (t : ℂ) • B) - 1 = _
    push_cast
    rw [smul_add, sub_smul, one_smul, smul_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, CStarRing.norm_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs0.le) h0),
    abs_of_nonpos (by linarith)]
  have h6 : s⁻¹ * t * ‖B‖ ≤ t * 2 :=
    mul_le_mul (mul_le_of_le_one_left h0 hs3) hB2 (norm_nonneg _) h0
  linarith

/-- A matrix close to the identity is invertible, and its inverse is close to the identity. -/
theorem LocalStability.isUnit_and_norm_inv_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {a : ℝ} (h : ‖A - 1‖ ≤ a) (ha : a ≤ 1 / 2) :
    IsUnit A ∧ ‖A⁻¹ - 1‖ ≤ 2 * a := by
  have hu : IsUnit A := by
    have h1 : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one h1
  refine ⟨hu, ?_⟩
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  have e : A⁻¹ - 1 = (A⁻¹ - 1) * (1 - A) + (1 - A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hinv, Matrix.one_mul]
    abel
  have h2 : ‖A⁻¹ - 1‖ ≤ ‖A⁻¹ - 1‖ * a + a := by
    conv_lhs => rw [e]
    rw [norm_sub_rev] at h
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))) h)
  nlinarith [norm_nonneg (A⁻¹ - 1)]

/-- For `t ≤ 1/6` the one-site matrices are invertible, with inverses within `6 t` of the identity. -/
theorem isUnit_noiseK {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 6) (z : NoiseIndex q) :
    IsUnit (noiseK t z) ∧ ‖(noiseK t z)⁻¹ - 1‖ ≤ 6 * t := by
  have h := isUnit_and_norm_inv_sub_one_le (norm_noiseK_sub_one_le h0 (by linarith) z) (by linarith)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

namespace LocalStability

/-! #### The moments of the random vector -/

/-- The vector `(1, z)` of Section 17.3. -/
def full (z : WeylLabel q → ℂ) (p : Fin q × Fin q) : ℂ := if h : p = 0 then 1 else z ⟨p, h⟩

/-- The diagonal scaling `(1, t, …, t)`. -/
def scale (t : ℝ) (p : Fin q × Fin q) : ℝ := if p = 0 then 1 else t

theorem noiseK_eq_sum (t : ℝ) (z : NoiseIndex q) :
    noiseK t z = ((√(norma q t))⁻¹ : ℂ) • ∑ p, ((scale t p : ℂ) * full z.1 p) • siteWeyl p := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Fin q × Fin q), siteWeyl_zero, noiseK, norma, smul_sum]
  congr 2
  · simp [scale, full]
  · refine sum_congr rfl fun j _ => ?_
    rw [scale, if_neg j.2, full, dif_neg j.2, smul_smul]

theorem noiseK_apply (t : ℝ) (z : NoiseIndex q) (i k : Fin q) :
    noiseK t z i k = ((√(norma q t))⁻¹ : ℂ) * ∑ p, (scale t p : ℂ) * full z.1 p * siteWeyl p i k := by
  rw [noiseK_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rfl

/-- Changing the sign of one entry. -/
def flipSign (j : WeylLabel q) : NoiseIndex q ≃ NoiseIndex q :=
  Function.Involutive.toPerm (fun z => ⟨Function.update z.1 j (-z.1 j), by
    obtain ⟨h1, h2⟩ := mem_noiseVectors.mp z.2
    refine mem_noiseVectors.mpr ⟨fun k => ?_, ?_⟩
    · rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self]
        rcases h1 k with h | h | h | h | h <;> simp [h]
      · rw [Function.update_of_ne hk]
        exact h1 k
    · refine (congrArg card (filter_congr fun k _ => ?_)).trans_le h2
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self, neg_ne_zero]
      · rw [Function.update_of_ne hk]⟩) fun z => by
    refine Subtype.ext ?_
    simp

theorem full_flipSign_self (j : WeylLabel q) (z : NoiseIndex q) :
    full (flipSign j z).1 j.1 = -full z.1 j.1 := by
  simp [full, j.2, flipSign]

theorem full_flipSign_of_ne {j : WeylLabel q} {p : Fin q × Fin q} (h : p ≠ j.1) (z : NoiseIndex q) :
    full (flipSign j z).1 p = full z.1 p := by
  unfold full
  split_ifs with h0
  · rfl
  · change Function.update z.1 j (-z.1 j) ⟨p, h0⟩ = _
    rw [Function.update_of_ne]
    exact fun h' => h (congrArg Subtype.val h')

/-- Averaging the signs kills every cross term. -/
theorem sum_full_mul_star {p p' : Fin q × Fin q} (h : p ≠ p') :
    ∑ z : NoiseIndex q, full z.1 p * star (full z.1 p') = 0 := by
  by_cases hp : p = 0
  · have hp' : p' ≠ 0 := fun h' => h (hp.trans h'.symm)
    have h1 := (flipSign ⟨p', hp'⟩).sum_comp fun z => full z.1 p * star (full z.1 p')
    have h2 : ∀ z : NoiseIndex q, full (flipSign ⟨p', hp'⟩ z).1 p *
        star (full (flipSign ⟨p', hp'⟩ z).1 p') = -(full z.1 p * star (full z.1 p')) := fun z => by
      rw [full_flipSign_self ⟨p', hp'⟩, full_flipSign_of_ne h, star_neg, mul_neg]
    simp only [h2, sum_neg_distrib] at h1
    exact self_eq_neg.mp h1.symm
  · have h1 := (flipSign ⟨p, hp⟩).sum_comp fun z => full z.1 p * star (full z.1 p')
    have h2 : ∀ z : NoiseIndex q, full (flipSign ⟨p, hp⟩ z).1 p *
        star (full (flipSign ⟨p, hp⟩ z).1 p') = -(full z.1 p * star (full z.1 p')) := fun z => by
      rw [full_flipSign_self ⟨p, hp⟩, full_flipSign_of_ne h.symm, neg_mul]
    simp only [h2, sum_neg_distrib] at h1
    exact self_eq_neg.mp h1.symm

/-- The weight of the conjugation with `U_p` in the sum of the maps `X ↦ K_z X K_zᴴ`. -/
def moment (t : ℝ) (p : Fin q × Fin q) : ℝ := scale t p ^ 2 * ∑ z : NoiseIndex q, ‖full z.1 p‖ ^ 2

theorem sum_moment (t : ℝ) :
    ∑ p : Fin q × Fin q, moment t p = Fintype.card (NoiseIndex q) * norma q t := by
  have hc : (Fintype.card (NoiseIndex q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : Fin q × Fin q)]
  have h1 : moment t (0 : Fin q × Fin q) = Fintype.card (NoiseIndex q) := by simp [moment, scale, full]
  have h2 : ∀ j : WeylLabel q, moment t j.1 = t ^ 2 * ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 := fun j => by
    simp [moment, scale, full, j.2]
  rw [h1, sum_congr rfl fun j _ => h2 j, ← mul_sum, sum_comm, norma, noiseEnergy]
  field_simp

theorem noiseK_mul_star (t : ℝ) (z : NoiseIndex q) (i k i' l : Fin q) :
    noiseK t z i k * star (noiseK t z i' l) = ((norma q t)⁻¹ : ℂ) *
      ∑ p, ∑ p', ((scale t p : ℂ) * scale t p' * (siteWeyl p i k * star (siteWeyl p' i' l))) *
        (full z.1 p * star (full z.1 p')) := by
  have hr := norma_pos (q := q) t
  have hs : ((√(norma q t))⁻¹ : ℂ) * star ((√(norma q t))⁻¹ : ℂ) = ((norma q t)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hr.le, Complex.ofReal_inv]
  rw [noiseK_apply, noiseK_apply, star_mul', star_sum, mul_mul_mul_comm, sum_mul_sum, hs]
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- The second moments of the entries. -/
theorem sum_noiseK_mul_star (t : ℝ) (i k i' l : Fin q) :
    ∑ z : NoiseIndex q, noiseK t z i k * star (noiseK t z i' l) =
      ((norma q t)⁻¹ : ℂ) * ∑ p, (moment t p : ℂ) * (siteWeyl p i k * star (siteWeyl p i' l)) := by
  simp only [noiseK_mul_star, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, sum_eq_single p]
  · rw [← mul_sum, moment]
    have h2 : ∀ z : NoiseIndex q, full z.1 p * star (full z.1 p) = ((‖full z.1 p‖ ^ 2 : ℝ) : ℂ) :=
      fun z => by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [sum_congr rfl fun z _ => h2 z]
    push_cast
    ring
  · intro p' _ hp'
    rw [← mul_sum, sum_full_mul_star hp'.symm, mul_zero]
  · simp

theorem inv_norma_mul_sum_moment (t : ℝ) (c : ℂ) :
    ((norma q t)⁻¹ : ℂ) * ∑ p : Fin q × Fin q, (moment t p : ℂ) * c =
      Fintype.card (NoiseIndex q) * c := by
  have hr : (norma q t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norma_pos t).ne'
  rw [← sum_mul, ← Complex.ofReal_sum, sum_moment]
  push_cast
  field_simp

/-- The average map is unital. -/
theorem sum_noiseK_mul_conjTranspose (t : ℝ) :
    ∑ z : NoiseIndex q, noiseK t z * (noiseK t z)ᴴ = (Fintype.card (NoiseIndex q) : ℂ) • 1 := by
  ext i j
  have h : ∀ p : Fin q × Fin q, ∑ k, siteWeyl p i k * star (siteWeyl p j k) =
      (1 : Matrix (Fin q) (Fin q) ℂ) i j := fun p => by
    rw [← mem_unitaryGroup_iff.mp (siteWeyl_mem_unitary p), mul_apply]
    rfl
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply]
  rw [sum_comm]
  simp only [sum_noiseK_mul_star, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, h]
  rw [inv_norma_mul_sum_moment, Matrix.smul_apply, smul_eq_mul]

/-- The average map is trace preserving. -/
theorem sum_conjTranspose_mul_noiseK (t : ℝ) :
    ∑ z : NoiseIndex q, (noiseK t z)ᴴ * noiseK t z = (Fintype.card (NoiseIndex q) : ℂ) • 1 := by
  ext i j
  have h : ∀ p : Fin q × Fin q, ∑ k, siteWeyl p k j * star (siteWeyl p k i) =
      (1 : Matrix (Fin q) (Fin q) ℂ) i j := fun p => by
    rw [← mem_unitaryGroup_iff'.mp (siteWeyl_mem_unitary p), mul_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply]
  rw [sum_comm]
  simp only [mul_comm (star _), sum_noiseK_mul_star, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, h]
  rw [inv_norma_mul_sum_moment, Matrix.smul_apply, smul_eq_mul]

/-! #### Coordinates of one-site maps -/

/-- The four values of the nonzero entries. -/
def phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem norm_phase (c : Fin 4) : ‖phase c‖ = 1 := by fin_cases c <;> simp [phase]

theorem phase_mem (c : Fin 4) : phase c = 0 ∨ phase c = 1 ∨ phase c = -1 ∨ phase c = Complex.I ∨
    phase c = -Complex.I := by fin_cases c <;> simp [phase]

theorem phase_sum_right (X X' D D' : ℂ) :
    ∑ c, phase c / 4 * ((X + phase c * D) * star (X' + phase c * D')) = X * star D' := by
  simp only [Fin.sum_univ_four, phase, star_add, star_mul']
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem phase_sum_left (X X' D D' : ℂ) :
    ∑ c, star (phase c) / 4 * ((X + phase c * D) * star (X' + phase c * D')) = D * star X' := by
  simp only [Fin.sum_univ_four, phase, star_add, star_mul']
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem phase_sum_diag (X X' D D' : ℂ) :
    ∑ c, (1 : ℂ) / 4 * ((X + phase c * D) * star (X' + phase c * D')) =
      X * star X' + D * star D' := by
  simp only [Fin.sum_univ_four, phase, star_add, star_mul']
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The vector with entries `a` at `j` and `b` at `k` (only `a` if `j = k`). -/
def pairVec (j k : WeylLabel q) (a b : ℂ) : WeylLabel q → ℂ :=
  fun l => if l = j then a else if l = k then b else 0

theorem pairVec_mem (j k : WeylLabel q) {a b : ℂ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = Complex.I ∨ a = -Complex.I)
    (hb : b = 0 ∨ b = 1 ∨ b = -1 ∨ b = Complex.I ∨ b = -Complex.I) :
    pairVec j k a b ∈ noiseVectors q := by
  refine mem_noiseVectors.mpr ⟨fun l => ?_, ?_⟩
  · unfold pairVec
    split_ifs
    exacts [ha, hb, Or.inl rfl]
  · refine (card_le_card (t := {j, k}) fun l hl => ?_).trans card_le_two
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact (mem_filter.mp hl).2 (by simp [pairVec, h.1, h.2])

/-- The indicator of a label. -/
def ind (p₀ p : Fin q × Fin q) : ℂ := if p = p₀ then 1 else 0

omit [NeZero q] in
theorem star_ind (p₀ p : Fin q × Fin q) : star (ind p₀ p) = ind p₀ p := by
  unfold ind; split_ifs <;> simp

theorem full_zero (p : Fin q × Fin q) : full (0 : WeylLabel q → ℂ) p = ind 0 p := by
  simp [full, ind]

theorem full_pairVec_self (j : WeylLabel q) (a b : ℂ) (p : Fin q × Fin q) :
    full (pairVec j j a b) p = ind 0 p + a * ind j.1 p := by
  unfold full ind pairVec
  by_cases h : p = 0
  · simp [h, j.2.symm]
  · simp only [dif_neg h, if_neg h, Subtype.ext_iff]
    split_ifs <;> ring

theorem full_pairVec {j k : WeylLabel q} (hjk : j ≠ k) (a b : ℂ) (p : Fin q × Fin q) :
    full (pairVec j k a b) p = ind 0 p + a * ind j.1 p + b * ind k.1 p := by
  unfold full ind pairVec
  by_cases h : p = 0
  · simp [h, j.2.symm, k.2.symm]
  · have h2 : p = j.1 → ¬ p = k.1 := fun h1 h2 => hjk (Subtype.ext (h1.symm.trans h2))
    simp only [dif_neg h, if_neg h, Subtype.ext_iff]
    by_cases h1 : p = j.1
    · rw [if_pos h1, if_pos h1, if_neg (h2 h1)]; ring
    · rw [if_neg h1, if_neg h1]; split_ifs <;> ring

/-- A finite combination of evaluations is a sum against a bounded coefficient function. -/
theorem exists_of_family {ζ κ : Type*} [Fintype ζ] [DecidableEq ζ] [Fintype κ] (u : κ → ζ)
    (c : κ → ℂ) : ∃ g : ζ → ℂ, (∀ z, ‖g z‖ ≤ ∑ a, ‖c a‖) ∧
      ∀ F : ζ → ℂ, ∑ z, g z * F z = ∑ a, c a * F (u a) := by
  refine ⟨fun z => ∑ a, if u a = z then c a else 0, fun z => (norm_sum_le _ _).trans
    (sum_le_sum fun a _ => ?_), fun F => ?_⟩
  · split_ifs
    exacts [le_rfl, norm_zero.trans_le (norm_nonneg _)]
  · simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by simp

/-- **Eq. (413).** The rank-one matrices of the vectors `(1, z)` span all matrices, with bounded
coefficients: zero gives the first diagonal entry, one entry its diagonal entry and the cross terms
with the first, and two entries the remaining cross terms. -/
theorem exists_coord (p₀ p₀' : Fin q × Fin q) : ∃ g : NoiseIndex q → ℂ, (∀ z, ‖g z‖ ≤ 2) ∧
    ∀ p p', ∑ z, g z * (full z.1 p * star (full z.1 p')) = ind p₀ p * ind p₀' p' := by
  by_cases h0 : p₀ = 0
  · by_cases h0' : p₀' = 0
    · obtain ⟨g, hg, hF⟩ := exists_of_family (fun _ : Unit => (⟨0, zero_mem_noiseVectors⟩ : NoiseIndex q))
        fun _ => 1
      refine ⟨g, fun z => (hg z).trans (by simp), fun p p' => ?_⟩
      rw [hF]
      simp [full_zero, star_ind, h0, h0']
    · let k : WeylLabel q := ⟨p₀', h0'⟩
      obtain ⟨g, hg, hF⟩ := exists_of_family (fun c : Fin 4 =>
        (⟨pairVec k k (phase c) 0, pairVec_mem k k (phase_mem c) (Or.inl rfl)⟩ : NoiseIndex q))
        fun c => phase c / 4
      refine ⟨g, fun z => (hg z).trans (by simp [norm_phase]), fun p p' => ?_⟩
      rw [hF]
      simp only [full_pairVec_self]
      rw [phase_sum_right, star_ind, h0]
  · let j : WeylLabel q := ⟨p₀, h0⟩
    by_cases h0' : p₀' = 0
    · obtain ⟨g, hg, hF⟩ := exists_of_family (fun c : Fin 4 =>
        (⟨pairVec j j (phase c) 0, pairVec_mem j j (phase_mem c) (Or.inl rfl)⟩ : NoiseIndex q))
        fun c => star (phase c) / 4
      refine ⟨g, fun z => (hg z).trans (by simp [norm_phase]), fun p p' => ?_⟩
      rw [hF]
      simp only [full_pairVec_self]
      rw [phase_sum_left, star_ind, h0']
    · let k : WeylLabel q := ⟨p₀', h0'⟩
      by_cases hjk : j = k
      · obtain ⟨g, hg, hF⟩ := exists_of_family (fun o : Option (Fin 4) => o.elim
          (⟨0, zero_mem_noiseVectors⟩ : NoiseIndex q) fun c =>
            ⟨pairVec j j (phase c) 0, pairVec_mem j j (phase_mem c) (Or.inl rfl)⟩)
          fun o => o.elim (-1) fun _ => 1 / 4
        refine ⟨g, fun z => (hg z).trans ?_, fun p p' => ?_⟩
        · rw [Fintype.sum_option]
          simp
          norm_num
        · rw [hF, Fintype.sum_option]
          simp only [Option.elim]
          simp only [full_pairVec_self, full_zero]
          rw [phase_sum_diag, star_ind, star_ind, show p₀' = p₀ from congrArg Subtype.val hjk.symm]
          ring
      · obtain ⟨g, hg, hF⟩ := exists_of_family (fun c : Fin 4 × Fin 4 =>
          (⟨pairVec j k (phase c.1) (phase c.2), pairVec_mem j k (phase_mem _) (phase_mem _)⟩ :
            NoiseIndex q)) fun c => star (phase c.1) / 4 * (phase c.2 / 4)
        refine ⟨g, fun z => (hg z).trans ?_, fun p p' => ?_⟩
        · simp [norm_phase]
          norm_num
        · rw [hF, Fintype.sum_prod_type]
          simp only [full_pairVec hjk]
          have h1 : ∀ c, ∑ c', star (phase c) / 4 * (phase c' / 4) *
              ((ind 0 p + phase c * ind j.1 p + phase c' * ind k.1 p) *
                star (ind 0 p' + phase c * ind j.1 p' + phase c' * ind k.1 p')) =
              star (phase c) / 4 * ((ind 0 p + phase c * ind j.1 p) *
                star (ind k.1 p' + phase c * 0)) := fun c => by
            rw [mul_zero, add_zero, ← phase_sum_right _ (ind 0 p' + phase c * ind j.1 p')
              (ind k.1 p), mul_sum]
            exact sum_congr rfl fun c' _ => by ring
          rw [sum_congr rfl fun c _ => h1 c, phase_sum_left, star_ind]

/-- **Eq. (414)** for the matrix units of Eq. (413), with the scaling by `(1, t, …, t)` undone. -/
theorem exists_coord_noiseK {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (p₀ p₀' : Fin q × Fin q) :
    ∃ g : NoiseIndex q → ℂ, (∀ z, ‖g z‖ ≤ 6 / t ^ 2) ∧ ∀ i k i' l,
      ∑ z, g z * (noiseK t z i k * star (noiseK t z i' l)) =
        siteWeyl p₀ i k * star (siteWeyl p₀' i' l) := by
  obtain ⟨g, hg, hF⟩ := exists_coord p₀ p₀'
  have hr := norma_pos (q := q) t
  have hsc : ∀ p : Fin q × Fin q, t ≤ scale t p := fun p => by
    unfold scale; split_ifs
    exacts [h1, le_rfl]
  have hsc0 : ∀ p : Fin q × Fin q, 0 < scale t p := fun p => h0.trans_le (hsc p)
  refine ⟨fun z => ((norma q t / (scale t p₀ * scale t p₀') : ℝ) : ℂ) * g z, fun z => ?_,
    fun i k i' l => ?_⟩
  · have h2' : 0 < norma q t / (scale t p₀ * scale t p₀') := div_pos hr (mul_pos (hsc0 _) (hsc0 _))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2']
    have h2 : norma q t / (scale t p₀ * scale t p₀') ≤ 3 / t ^ 2 := by
      rw [sq]
      exact div_le_div₀ (by norm_num) (norma_le h0.le h1) (by positivity)
        (mul_le_mul (hsc _) (hsc _) h0.le (hsc0 _).le)
    calc _ ≤ 3 / t ^ 2 * 2 := mul_le_mul h2 (hg z) (norm_nonneg _) (by positivity)
      _ = 6 / t ^ 2 := by ring
  · have h3 : ∀ z : NoiseIndex q, ((norma q t / (scale t p₀ * scale t p₀') : ℝ) : ℂ) * g z *
        (noiseK t z i k * star (noiseK t z i' l)) = ((scale t p₀ : ℂ) * scale t p₀')⁻¹ *
        ∑ p, ∑ p', ((scale t p : ℂ) * scale t p' * (siteWeyl p i k * star (siteWeyl p' i' l))) *
          (g z * (full z.1 p * star (full z.1 p'))) := fun z => by
      have hr' : (norma q t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have h4 : ((norma q t / (scale t p₀ * scale t p₀') : ℝ) : ℂ) * g z * ((norma q t)⁻¹ : ℂ) =
          ((scale t p₀ : ℂ) * scale t p₀')⁻¹ * g z := by push_cast; field_simp
      rw [noiseK_mul_star, ← mul_assoc, h4, mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun p' _ => by ring
    rw [sum_congr rfl fun z _ => h3 z, ← mul_sum, sum_comm]
    simp only [sum_comm (s := (univ : Finset (NoiseIndex q))), ← mul_sum, hF]
    have h4 : (scale t p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsc0 p₀).ne'
    have h5 : (scale t p₀' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsc0 p₀').ne'
    simp only [ind, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    field_simp

end LocalStability

end OneSite

namespace LocalStability

/-! #### Ordered products -/

section Lists

/-- A list product of pointwise products splits if the second factors commute with the first. -/
theorem prod_map_mul_of_commute {M κ : Type*} [Monoid M] (l : List κ) (f g : κ → M)
    (h : ∀ a b, Commute (g a) (f b)) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : Commute (g a) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact h a b
    simp only [List.map_cons, List.prod_cons, ih]
    rw [mul_assoc, mul_assoc, ← mul_assoc (g a), h1.eq, mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factors selected by a set `A`, with `E` in the place marked `none`. -/
def pick {M : Type*} [One M] (Λ : ι → M) (A : Finset ι) (E : M) (o : Option ι) : M :=
  o.elim E fun i => if i ∈ A then Λ i else 1

/-- Expanding an ordered product of factors `1 + Λ i` with one factor `E` in between. -/
theorem prod_map_one_add {R : Type*} [Semiring R] (Λ : ι → R) (E : R) (l : List (Option ι))
    (hl : l.Nodup) : (l.map fun o => o.elim E fun i => 1 + Λ i).prod =
      ∑ A ∈ ({i | some i ∈ l} : Finset ι).powerset, (l.map (pick Λ A E)).prod := by
  induction l with
  | nil => simp
  | cons o l ih =>
    obtain ⟨ho, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, ih hl]
    cases o with
    | none =>
      simp only [List.mem_cons, reduceCtorEq, false_or, List.map_cons, List.prod_cons, mul_sum]
      rfl
    | some i =>
      have e : ({j | some j ∈ some i :: l} : Finset ι) = insert i ({j | some j ∈ l} : Finset ι) := by
        ext j; simp
      have hi : i ∉ ({j | some j ∈ l} : Finset ι) := by simpa using ho
      rw [e, sum_powerset_insert hi]
      simp only [Option.elim_some, add_mul, one_mul, List.map_cons, List.prod_cons, mul_sum,
        sum_add_distrib]
      refine congrArg₂ (fun x y : R => x + y) (sum_congr rfl fun A hA => ?_) (sum_congr rfl fun A _ => ?_)
      · have hiA : i ∉ A := fun h => hi (mem_powerset.mp hA h)
        simp [pick, hiA]
      · have h1 : pick Λ (insert i A) E (some i) = Λ i := by simp [pick]
        rw [h1]
        congr 2
        refine List.map_congr_left fun o ho' => ?_
        cases o with
        | none => rfl
        | some j =>
          have hj : j ≠ i := fun h => ho (h ▸ ho')
          simp [pick, hj]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_map_elim_one {M : Type*} [Monoid M] (N : M) {l : List (Option ι)} (hl : l.Nodup)
    (h : none ∈ l) : (l.map fun o => o.elim N fun _ => 1).prod = N := by
  induction l with
  | nil => simp at h
  | cons o l ih =>
    obtain ⟨ho, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    cases o with
    | none =>
      rw [List.prod_eq_one, mul_one, Option.elim_none]
      intro x hx
      obtain ⟨o, ho', rfl⟩ := List.mem_map.mp hx
      cases o with
      | none => exact absurd ho' ho
      | some i => rfl
    | some i => rw [ih hl' (by simpa using h), Option.elim_some, one_mul]

end Lists

end LocalStability

/-! ### Superoperators on many sites -/

namespace LocalStability

/-- A map `X ↦ ∑ K_a X K_aᴴ` with `∑ K_a K_aᴴ = c` has norm at most `c`. -/
theorem norm_sum_conj_le {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (K : κ → Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∑ a, K a * (K a)ᴴ = (c : ℂ) • 1)
    (X : Matrix n n ℂ) : ‖∑ a, K a * X * (K a)ᴴ‖ ≤ c * ‖X‖ := by
  classical
  let D : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (n × κ) (n × κ) ℂ :=
    { toFun := fun X => blockDiagonal fun _ => X
      map_one' := blockDiagonal_one
      map_mul' := fun X Y => blockDiagonal_mul (fun _ => X) fun _ => Y
      map_zero' := blockDiagonal_zero
      map_add' := fun X Y => blockDiagonal_add (fun _ => X) fun _ => Y
      commutes' := fun r => by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp [blockDiagonal_apply, algebraMap_matrix_apply]
        aesop
      map_star' := fun X => (blockDiagonal_conjTranspose fun _ => X).symm }
  let R : Matrix n (n × κ) ℂ := of fun i p => K p.2 i p.1
  have hD : ∀ X : Matrix n n ℂ, R * D X * Rᴴ = ∑ a, K a * X * (K a)ᴴ := fun X => by
    ext i j
    have h1 : ∀ p : n × κ, (R * D X) i p = (K p.2 * X) i p.1 := fun p => by
      rw [mul_apply, mul_apply, Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      change ∑ a, K a i k * blockDiagonal (fun _ => X) (k, a) p = _
      simp [blockDiagonal_apply]
    rw [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_apply]
    exact sum_congr rfl fun k _ => by rw [h1]; rfl
  have h1 : R * Rᴴ = (c : ℂ) • 1 := by
    have := hD 1
    simpa only [map_one, Matrix.mul_one, h] using this
  have h2 : ‖R‖ * ‖R‖ ≤ c := by
    have h3 := l2_opNorm_conjTranspose_mul_self Rᴴ
    rw [conjTranspose_conjTranspose, h1, l2_opNorm_conjTranspose] at h3
    rw [← h3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (norm_one_submatrix_le Function.injective_id)
  rw [← hD]
  calc ‖R * D X * Rᴴ‖ ≤ ‖R * D X‖ * ‖Rᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖R‖ * ‖D X‖ * ‖Rᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖R‖ * ‖R‖ * ‖D X‖ := by rw [l2_opNorm_conjTranspose]; ring
    _ ≤ c * ‖X‖ := mul_le_mul h2 (norm_starAlgHom_le D X) (norm_nonneg _) hc

end LocalStability

section SuperOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- `Λ` is local on `S`: it is a bimodule map over the operators supported off `S`. -/
def LocalMap (S : Finset V) (Λ : Op V q →ₗ[ℂ] Op V q) : Prop :=
  ∀ A B X : Op V q, SupportedOn Sᶜ A → SupportedOn Sᶜ B → Λ (A * X * B) = A * Λ X * B

/-- `Λ` preserves Hermiticity. -/
def HermMap (Λ : Op V q →ₗ[ℂ] Op V q) : Prop := ∀ X, Λ Xᴴ = (Λ X)ᴴ

/-- `Λ` has norm at most `ε` as a map on the operators on all sites, spectators included. -/
def MapNormLE (Λ : Op V q →ₗ[ℂ] Op V q) (ε : ℝ) : Prop := ∀ X, ‖Λ X‖ ≤ ε * ‖X‖

/-- The map `X ↦ A X Bᴴ`. For `A = B = K` it is the congruence map `A_K` of Eq. (410). -/
def conjPair (A B : Op V q) : Op V q →ₗ[ℂ] Op V q where
  toFun X := A * X * Bᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

variable {S S' T : Finset V} {Λ Λ' : Module.End ℂ (Op V q)} {ε ε' : ℝ}

theorem conjPair_apply (A B X : Op V q) : conjPair A B X = A * X * Bᴴ := rfl

theorem conjPair_mul (A B A' B' : Op V q) :
    (conjPair A B * conjPair A' B' : Module.End ℂ (Op V q)) = conjPair (A * A') (B * B') := by
  refine LinearMap.ext fun X => ?_
  rw [Module.End.mul_apply]
  simp only [conjPair_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem conjPair_one : conjPair (1 : Op V q) 1 = (1 : Module.End ℂ (Op V q)) :=
  LinearMap.ext fun X => by simp [conjPair_apply]

/-! #### Closure properties -/

theorem LocalMap.one (S : Finset V) : LocalMap S (1 : Module.End ℂ (Op V q)) := fun _ _ _ _ _ => rfl

theorem LocalMap.mono (h : LocalMap S Λ) (hS : S ⊆ S') : LocalMap S' Λ := fun A B X hA hB =>
  h A B X (hA.mono (compl_subset_compl.mpr hS)) (hB.mono (compl_subset_compl.mpr hS))

theorem LocalMap.mul (h : LocalMap S Λ) (h' : LocalMap S Λ') : LocalMap S (Λ * Λ') :=
  fun A B X hA hB => by rw [Module.End.mul_apply, h' A B X hA hB, h A B _ hA hB]; rfl

theorem LocalMap.add (h : LocalMap S Λ) (h' : LocalMap S Λ') : LocalMap S (Λ + Λ') :=
  fun A B X hA hB => by
    simp only [LinearMap.add_apply, h A B X hA hB, h' A B X hA hB, Matrix.mul_add, Matrix.add_mul]

theorem LocalMap.sub (h : LocalMap S Λ) (h' : LocalMap S Λ') : LocalMap S (Λ - Λ') :=
  fun A B X hA hB => by
    simp only [LinearMap.sub_apply, h A B X hA hB, h' A B X hA hB, Matrix.mul_sub, Matrix.sub_mul]

theorem LocalMap.smul (h : LocalMap S Λ) (c : ℂ) : LocalMap S (c • Λ) := fun A B X hA hB => by
  simp only [LinearMap.smul_apply, h A B X hA hB, mul_smul_comm, smul_mul_assoc]

theorem LocalMap.sum {ι : Type*} {s : Finset ι} {f : ι → Module.End ℂ (Op V q)}
    (h : ∀ i ∈ s, LocalMap S (f i)) : LocalMap S (∑ i ∈ s, f i) := fun A B X hA hB => by
  simp only [LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun i hi => h i hi A B X hA hB

/-- The normalized partial trace over `S` is local on `S`. -/
theorem localMap_expect (S : Finset V) : LocalMap (q := q) S (expect S) :=
  fun _ _ X hA hB => expect_mul_mul hA hB X

/-- The conjugation with operators supported on `S` is local on `S`. -/
theorem localMap_conjPair {A B : Op V q} (hA : SupportedOn S A) (hB : SupportedOn S B) :
    LocalMap S (conjPair A B) := fun C D X hC hD => by
  have h1 : A * C = C * A := hA.mul_comm hC disjoint_compl_right
  have h2 : D * Bᴴ = Bᴴ * D := hD.mul_comm hB.conjTranspose disjoint_compl_left
  simp only [conjPair_apply, Matrix.mul_assoc, h2]
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem HermMap.one : HermMap (1 : Module.End ℂ (Op V q)) := fun _ => rfl

omit [Fintype V] [DecidableEq V] in
theorem HermMap.mul (h : HermMap Λ) (h' : HermMap Λ') : HermMap (Λ * Λ') := fun X => by
  rw [Module.End.mul_apply, h', h, Module.End.mul_apply]

omit [Fintype V] [DecidableEq V] in
theorem HermMap.add (h : HermMap Λ) (h' : HermMap Λ') : HermMap (Λ + Λ') := fun X => by
  rw [LinearMap.add_apply, h, h', LinearMap.add_apply, conjTranspose_add]

theorem hermMap_conjPair (K : Op V q) : HermMap (conjPair K K) := fun X => by
  simp only [conjPair_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem MapNormLE.one : MapNormLE (1 : Module.End ℂ (Op V q)) 1 := fun X => (one_mul ‖X‖).ge

theorem MapNormLE.mul (h : MapNormLE Λ ε) (h' : MapNormLE Λ' ε') (hε : 0 ≤ ε) :
    MapNormLE (Λ * Λ') (ε * ε') := fun X =>
  (h _).trans ((mul_le_mul_of_nonneg_left (h' X) hε).trans_eq (mul_assoc _ _ _).symm)

theorem MapNormLE.mono (h : MapNormLE Λ ε) (hε : ε ≤ ε') : MapNormLE Λ ε' :=
  fun X => (h X).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

theorem MapNormLE.nonneg [NeZero q] (h : MapNormLE Λ ε) : 0 ≤ ε := by
  have h1 := (norm_nonneg _).trans (h 1)
  rwa [CStarRing.norm_one, mul_one] at h1

/-! #### The Weyl expansion of a local map -/

/-- The map `X ↦ W_w X W_{w'}ᴴ` for Weyl operators on `S`. -/
abbrev LocalStability.conjWeyl (w w' : S → Fin q × Fin q) : Op V q →ₗ[ℂ] Op V q :=
  conjPair (weyl w) (weyl w')

/-- Every operator is a combination of the Weyl operators on `S` with coefficients supported off
`S`. -/
theorem LocalStability.sum_weyl_mul_expect (S : Finset V) (X : Op V q) :
    ∑ w : S → Fin q × Fin q, weyl w * expect S ((weyl w)ᴴ * X) = X := by
  ext i j
  rcases isEmpty_or_nonempty (S → Fin q) with hE | ⟨⟨a₀⟩⟩
  · exact (hE.false (S.restrict i)).elim
  have h1 : ∀ w : S → Fin q × Fin q, (weyl w * expect S ((weyl w)ᴴ * X)) i j =
      ((q : ℂ) ^ #S)⁻¹ * ∑ b : S → Fin q, ∑ e : S → Fin q,
        weylAll w (S.restrict i) (S.restrict j) * star (weylAll w e b) *
          X (Function.updateFinset i S e) (Function.updateFinset j S b) := fun w => by
    rw [weyl, embed_mul_apply, sum_eq_single (S.restrict j)]
    · rw [expect_apply, if_pos, mul_left_comm, mul_sum]
      · congr 1
        refine sum_congr rfl fun b _ => ?_
        rw [← embed_conjTranspose, embed_mul_apply, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [Function.restrict_updateFinset, conjTranspose_apply, mul_assoc,
          ((agreeOff_updateFinset i _).trans (agreeOff_updateFinset _ b)).symm.updateFinset_eq e]
      · intro x hx
        simp [Function.updateFinset, hx]
    · intro a _ ha
      rw [expect_apply, if_neg, mul_zero]
      intro h
      refine ha (funext fun x => ?_)
      simpa [Function.updateFinset] using h x x.2
    · simp
  rw [Matrix.sum_apply, sum_congr rfl fun w _ => h1 w, ← mul_sum, sum_comm,
    sum_congr rfl fun b _ => sum_comm]
  have h2 : ∀ b e : S → Fin q, ∑ w : S → Fin q × Fin q,
      weylAll w (S.restrict i) (S.restrict j) * star (weylAll w e b) *
        X (Function.updateFinset i S e) (Function.updateFinset j S b) =
      if S.restrict i = e ∧ S.restrict j = b then (q : ℂ) ^ #S *
        X (Function.updateFinset i S e) (Function.updateFinset j S b) else 0 := fun b e => by
    rw [← sum_mul, sum_weylAll, Fintype.card_coe, ite_mul, zero_mul]
  simp only [h2, ite_and, sum_ite_eq, mem_univ, if_true, Function.updateFinset_restrict]
  rw [inv_mul_cancel_left₀ (pow_card_ne_zero S i)]

/-- A local map sends operators supported on `S` to operators supported on `S`. -/
theorem LocalMap.supportedOn (h : LocalMap S Λ) {A : Op V q} (hA : SupportedOn S A) :
    SupportedOn S (Λ A) := by
  rw [← compl_compl S, supportedOn_compl_iff_commute]
  intro U _ hU
  have h1 := h 1 U A (SupportedOn.one _) hU
  have h2 := h U 1 A hU (SupportedOn.one _)
  rw [Matrix.one_mul, Matrix.one_mul] at h1
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  rw [Commute, SemiconjBy, ← h1, ← h2, hA.mul_comm hU disjoint_compl_right]

/-- A local map is a combination of the maps `X ↦ W_w X W_{w'}ᴴ` with Weyl operators on its support.
The coefficients are bounded by its norm. -/
theorem LocalMap.exists_weyl [NeZero q] (h : LocalMap S Λ) :
    ∃ a : (S → Fin q × Fin q) → (S → Fin q × Fin q) → ℂ,
      (∀ ε, MapNormLE Λ ε → ∀ w w', ‖a w w'‖ ≤ ε) ∧
      Λ = ∑ w, ∑ w', a w w' • LocalStability.conjWeyl w w' := by
  have hq : (q : ℂ) ^ (2 * #S) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hcard : Fintype.card (S → Fin q × Fin q) = q ^ (2 * #S) := by simp [pow_mul, sq]
  -- the left factor that goes with `W_{w'}`
  let B : (S → Fin q × Fin q) → Op V q := fun w' =>
    ((q : ℂ) ^ (2 * #S))⁻¹ • ∑ w : S → Fin q × Fin q, Λ (weyl w) * weyl w' * (weyl w)ᴴ
  have hB : ∀ w', SupportedOn S (B w') := fun w' => SupportedOn.smul _ (SupportedOn.sum fun w _ =>
    ((h.supportedOn (supportedOn_weyl w)).mul (supportedOn_weyl w')).mul
      (supportedOn_weyl w).conjTranspose)
  have hBn : ∀ ε, MapNormLE Λ ε → ∀ w', ‖B w'‖ ≤ ε := fun ε hε w' => by
    have h1 : ∀ w : S → Fin q × Fin q, ‖Λ (weyl w) * weyl w' * (weyl w)ᴴ‖ ≤ ε := fun w => by
      have h2 : ‖Λ (weyl w)‖ ≤ ε := by
        have := hε (weyl w)
        rwa [CStarRing.norm_of_mem_unitary (weyl_mem_unitary w), mul_one] at this
      refine le_trans (le_of_eq ?_) h2
      rw [← star_eq_conjTranspose, CStarRing.norm_mul_mem_unitary _
        (Unitary.star_mem (weyl_mem_unitary w)), CStarRing.norm_mul_mem_unitary _
        (weyl_mem_unitary w')]
    have h3 := norm_sum_le_of_le univ fun w _ => h1 w
    rw [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at h3
    have hq' : (0 : ℝ) < (q : ℝ) ^ (2 * #S) := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
    simp only [B]
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hq']
    exact h3
  refine ⟨fun w w' => weylCoeff (B w') w,
    fun ε hε w w' => (norm_weylCoeff_le _ _).trans (hBn ε hε w'), ?_⟩
  refine LinearMap.ext fun X => ?_
  have h1 : Λ X = ∑ w', B w' * X * (weyl w')ᴴ := by
    conv_lhs => rw [← LocalStability.sum_weyl_mul_expect S X]
    have h2 : ∀ w : S → Fin q × Fin q, Λ (weyl w * expect S ((weyl w)ᴴ * X)) =
        ((q : ℂ) ^ (2 * #S))⁻¹ • ∑ w' : S → Fin q × Fin q,
          Λ (weyl w) * weyl w' * (weyl w)ᴴ * X * (weyl w')ᴴ := fun w => by
      have h3 := h 1 (expect S ((weyl w)ᴴ * X)) (weyl w) (SupportedOn.one _) (supportedOn_expect _ _)
      rw [Matrix.one_mul, Matrix.one_mul] at h3
      rw [h3, ← average_weyl, mul_smul_comm, Matrix.mul_sum]
      simp only [Matrix.mul_assoc]
    rw [map_sum, sum_congr rfl fun w _ => h2 w, ← smul_sum, sum_comm, smul_sum]
    refine sum_congr rfl fun w' _ => ?_
    simp only [B, smul_mul_assoc, Matrix.sum_mul]
  rw [h1, sum_comm]
  simp only [LinearMap.sum_apply]
  refine sum_congr rfl fun w' _ => ?_
  conv_lhs => rw [← (hB w').sum_weyl]
  simp only [Matrix.sum_mul, smul_mul_assoc, LinearMap.smul_apply, conjPair_apply]

/-- Local maps with disjoint supports commute. -/
theorem LocalMap.commute [NeZero q] (h : LocalMap S Λ) (h' : LocalMap S' Λ') (hd : Disjoint S S') :
    Commute Λ Λ' := by
  obtain ⟨a, -, rfl⟩ := h.exists_weyl
  refine LinearMap.ext fun X => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    conjPair_apply]
  refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
  rw [h' _ _ _ ((supportedOn_weyl w).compl_of_disjoint hd)
    ((supportedOn_weyl w').conjTranspose.compl_of_disjoint hd)]

end SuperOperators

/-! ### Products of the one-site matrices -/

section Noise
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The product matrix `K_z = ⊗_x K_{z_x}`. -/
def noiseAll (t : ℝ) (z : V → NoiseIndex q) : Op V q := productOp fun x => noiseK t (z x)

/-- The part of `K_z` on the sites of `R`. -/
def noiseOn (t : ℝ) (R : Finset V) (z : V → NoiseIndex q) : Op V q :=
  productOp fun x => if x ∈ R then noiseK t (z x) else 1

/-- The map `E` of Section 17.3: the average of the congruence maps `X ↦ K_z X K_zᴴ`. -/
def noiseMap (t : ℝ) : Op V q →ₗ[ℂ] Op V q :=
  (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ • ∑ z : V → NoiseIndex q, conjPair (noiseAll t z) (noiseAll t z)

theorem noiseMap_apply (t : ℝ) (X : Op V q) : noiseMap t X = (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ •
    ∑ z : V → NoiseIndex q, noiseAll t z * X * (noiseAll t z)ᴴ := by
  simp only [noiseMap, LinearMap.smul_apply, LinearMap.sum_apply, conjPair_apply]

namespace LocalStability

omit [NeZero q] in
theorem supportedOn_productOp {R : Finset V} {M : V → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ x, x ∉ R → M x = 1) : SupportedOn R (productOp M) where
  zero i j hij := by
    simp only [AgreeOff, not_forall] at hij
    obtain ⟨x, hx, hne⟩ := hij
    rw [productOp_apply]
    exact prod_eq_zero (mem_univ x) (by rw [h x hx, one_apply_ne hne])
  same i j i' j' hij hij' hi hj := by
    rw [productOp_apply, productOp_apply]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ R
    · rw [hi x hx, hj x hx]
    · rw [h x hx, hij x hx, hij' x hx, one_apply_eq, one_apply_eq]

omit [NeZero q] in
theorem weyl_eq_productOp {R : Finset V} (w : R → Fin q × Fin q) :
    weyl w = productOp fun x => if h : x ∈ R then siteWeyl (w ⟨x, h⟩) else 1 := by
  ext i j
  rw [weyl, embed_apply, productOp_apply, ← prod_mul_prod_compl R]
  have h1 : ∏ x ∈ R, (if h : x ∈ R then siteWeyl (w ⟨x, h⟩) else 1) (i x) (j x) =
      weylAll w (R.restrict i) (R.restrict j) := by
    rw [weylAll, productOp_apply, ← prod_coe_sort]
    exact prod_congr rfl fun x _ => by rw [dif_pos x.2]; rfl
  have h2 : ∏ x ∈ Rᶜ, (if h : x ∈ R then siteWeyl (w ⟨x, h⟩) else 1) (i x) (j x) =
      if AgreeOff R i j then 1 else 0 := by
    have h3 : ∀ x ∈ Rᶜ, (if h : x ∈ R then siteWeyl (w ⟨x, h⟩) else 1) (i x) (j x) =
        if i x = j x then 1 else 0 := fun x hx => by
      rw [dif_neg (mem_compl.mp hx), one_apply]
    rw [prod_congr rfl h3, prod_ite_zero, prod_const_one]
    exact ite_congr (propext (by simp only [mem_compl, AgreeOff])) (fun _ => rfl) fun _ => rfl
  rw [h1, h2]
  split_ifs <;> simp

omit [DecidableEq V] [NeZero q] in
theorem sum_productOp [DecidableEq V] {ζ : Type*} [Fintype ζ] (f : V → ζ → Matrix (Fin q) (Fin q) ℂ) :
    ∑ z : V → ζ, productOp (fun x => f x (z x)) = productOp fun x => ∑ a, f x a := by
  ext i j
  simp only [Matrix.sum_apply, productOp_apply]
  exact (Fintype.prod_sum fun x a => f x a (i x) (j x)).symm

omit [DecidableEq V] [NeZero q] in
theorem productOp_smul (c : V → ℂ) (M : V → Matrix (Fin q) (Fin q) ℂ) :
    productOp (fun x => c x • M x) = (∏ x, c x) • productOp M := by
  ext i j
  simp only [productOp_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

theorem supportedOn_noiseOn (t : ℝ) (R : Finset V) (z : V → NoiseIndex q) :
    SupportedOn R (noiseOn t R z) := supportedOn_productOp fun _ hx => if_neg hx

theorem noiseOn_univ (t : ℝ) (z : V → NoiseIndex q) : noiseOn t univ z = noiseAll t z := by
  simp [noiseOn, noiseAll]

theorem noiseOn_empty (t : ℝ) (z : V → NoiseIndex q) : noiseOn t ∅ z = 1 := by
  simp [noiseOn, productOp_one]

theorem sum_noiseOn_mul_conjTranspose (t : ℝ) (R : Finset V) :
    ∑ z : V → NoiseIndex q, noiseOn t R z * (noiseOn t R z)ᴴ =
      (Fintype.card (V → NoiseIndex q) : ℂ) • 1 := by
  have h1 : ∀ z : V → NoiseIndex q, noiseOn t R z * (noiseOn t R z)ᴴ = productOp fun x =>
      if x ∈ R then noiseK t (z x) * (noiseK t (z x))ᴴ else 1 := fun z => by
    rw [noiseOn, productOp_conjTranspose, productOp_mul]
    congr 1
    funext x
    split_ifs <;> simp
  rw [sum_congr rfl fun z _ => h1 z,
    sum_productOp fun x a => if x ∈ R then noiseK t a * (noiseK t a)ᴴ else 1]
  have h2 : ∀ x : V, (∑ a : NoiseIndex q, if x ∈ R then noiseK t a * (noiseK t a)ᴴ else 1) =
      (Fintype.card (NoiseIndex q) : ℂ) • 1 := fun x => by
    split_ifs
    · exact sum_noiseK_mul_conjTranspose t
    · rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [h2]
  rw [productOp_smul, productOp_one, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

theorem sum_conjTranspose_mul_noiseAll (t : ℝ) :
    ∑ z : V → NoiseIndex q, (noiseAll t z)ᴴ * noiseAll t z =
      (Fintype.card (V → NoiseIndex q) : ℂ) • 1 := by
  simp only [noiseAll, productOp_conjTranspose, productOp_mul]
  rw [sum_productOp fun (_ : V) a => (noiseK t a)ᴴ * noiseK t a]
  simp only [sum_conjTranspose_mul_noiseK]
  rw [productOp_smul, productOp_one, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

/-! #### Combinations of the congruence maps -/

/-- The map `E_z c(z) A_{K_z}`, with the matrices `K_z` restricted to the sites of `R`. -/
def blend (t : ℝ) (R : Finset V) (c : (V → NoiseIndex q) → ℂ) : Op V q →ₗ[ℂ] Op V q :=
  (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ • ∑ z, c z • conjPair (noiseOn t R z) (noiseOn t R z)

theorem blend_apply (t : ℝ) (R : Finset V) (c : (V → NoiseIndex q) → ℂ) (X : Op V q) :
    blend t R c X = (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ •
      ∑ z, c z • (noiseOn t R z * X * (noiseOn t R z)ᴴ) := by
  simp only [blend, LinearMap.smul_apply, LinearMap.sum_apply, conjPair_apply]

theorem card_ne_zero : (Fintype.card (V → NoiseIndex q) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem noiseMap_eq_blend (t : ℝ) : noiseMap (V := V) (q := q) t = blend t univ fun _ => 1 := by
  simp only [noiseMap, blend, noiseOn_univ, one_smul]

theorem blend_sum {ι : Type*} (t : ℝ) (R : Finset V) (s : Finset ι) (a : ι → ℂ)
    (c : ι → (V → NoiseIndex q) → ℂ) :
    blend t R (fun z => ∑ i ∈ s, a i * c i z) = ∑ i ∈ s, a i • blend t R (c i) := by
  simp only [blend, sum_smul, SemigroupAction.mul_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by rw [smul_comm]

theorem localMap_blend (t : ℝ) (R : Finset V) (c : (V → NoiseIndex q) → ℂ) :
    LocalMap R (blend t R c) :=
  LocalMap.smul (LocalMap.sum fun z _ => LocalMap.smul
    (localMap_conjPair (supportedOn_noiseOn t R z) (supportedOn_noiseOn t R z)) _) _

theorem mapNormLE_blend_one (t : ℝ) (R : Finset V) :
    MapNormLE (blend (q := q) t R fun _ => 1) 1 := fun X => by
  have h := norm_sum_conj_le (fun z : V → NoiseIndex q => noiseOn t R z)
    (Nat.cast_nonneg (Fintype.card (V → NoiseIndex q)))
    (by rw [sum_noiseOn_mul_conjTranspose, Complex.ofReal_natCast]) X
  have hN : (0 : ℝ) < Fintype.card (V → NoiseIndex q) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [blend_apply, one_smul, one_mul]
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  exact h

theorem blend_conjTranspose (t : ℝ) (R : Finset V) (c : (V → NoiseIndex q) → ℂ) (X : Op V q) :
    (blend t R c Xᴴ)ᴴ = blend t R (fun z => star (c z)) X := by
  simp only [blend_apply, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, star_inv₀, star_natCast]

theorem hermMap_blend_one (t : ℝ) (R : Finset V) :
    HermMap (blend (q := q) t R fun _ => 1) := fun X => by
  have h := blend_conjTranspose (q := q) t R (fun _ => 1) X
  rw [star_one] at h
  rw [← h, conjTranspose_conjTranspose]

/-- Two configurations combined: `z` on `R` and `z'` elsewhere. -/
def merge {ζ : Type*} (R : Finset V) (z z' : V → ζ) : V → ζ := fun x => if x ∈ R then z x else z' x

/-- Exchanging the values on `R` of two configurations. -/
def mergeEquiv (ζ : Type*) (R : Finset V) : (V → ζ) × (V → ζ) ≃ (V → ζ) × (V → ζ) :=
  Function.Involutive.toPerm (fun p => (merge R p.1 p.2, merge R p.2 p.1)) fun p => by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
    · simp only [merge]
      split_ifs <;> rfl

theorem noiseOn_mul_noiseOn (t : ℝ) {R R' : Finset V} (hd : Disjoint R R')
    (z z' : V → NoiseIndex q) :
    noiseOn t R z * noiseOn t R' z' = noiseOn t (R ∪ R') (merge R z z') := by
  rw [noiseOn, noiseOn, productOp_mul, noiseOn]
  congr 1
  funext x
  by_cases hx : x ∈ R
  · have hx' : x ∉ R' := disjoint_left.mp hd hx
    simp [merge, hx, hx']
  · simp [merge, hx]

/-- Disjoint regions are independent. -/
theorem blend_mul (t : ℝ) {R R' : Finset V} (hd : Disjoint R R') {c c' : (V → NoiseIndex q) → ℂ}
    (hc : DependsOn c R) (hc' : DependsOn c' R') :
    (blend t R c * blend t R' c' : Module.End ℂ (Op V q)) =
      blend t (R ∪ R') fun z => c z * c' z := by
  set F : (V → NoiseIndex q) → Module.End ℂ (Op V q) := fun z =>
    (c z * c' z) • conjPair (noiseOn t (R ∪ R') z) (noiseOn t (R ∪ R') z) with hF
  have h1 : ∀ z z', (c z • conjPair (noiseOn t R z) (noiseOn t R z) : Module.End ℂ (Op V q)) *
      (c' z' • conjPair (noiseOn t R' z') (noiseOn t R' z')) = F (merge R z z') := fun z z' => by
    have h2 : c (merge R z z') = c z := hc fun x hx => if_pos hx
    have h3 : c' (merge R z z') = c' z' := hc' fun x hx => if_neg (disjoint_right.mp hd hx)
    rw [smul_mul_smul_comm, conjPair_mul, noiseOn_mul_noiseOn t hd, hF]
    simp only [h2, h3]
  have h4 : ∑ z, ∑ z', F (merge R z z') = (Fintype.card (V → NoiseIndex q) : ℂ) • ∑ z, F z := by
    rw [← Fintype.sum_prod_type']
    refine ((mergeEquiv (NoiseIndex q) R).sum_comp fun p => F p.1).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ← smul_sum]
    rw [Nat.cast_smul_eq_nsmul]
  have h5 : (blend t R c * blend t R' c' : Module.End ℂ (Op V q)) =
      ((Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ * (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹) •
        ∑ z, ∑ z', F (merge R z z') := by
    simp only [blend]
    rw [smul_mul_smul_comm, sum_mul_sum]
    simp only [h1]
  rw [h5, h4, smul_smul, mul_assoc, inv_mul_cancel₀ card_ne_zero, mul_one]
  rfl

omit [NeZero q] in
theorem mul_mul_conjTranspose_entry (A X B : Op V q) (i j : Word V q) :
    (A * X * Bᴴ) i j = ∑ l, ∑ k, X k l * (A i k * star (B j l)) := by
  rw [mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_apply, sum_mul]
  exact sum_congr rfl fun k _ => by rw [conjTranspose_apply]; ring

/-- The maps `X ↦ W_w X W_{w'}ᴴ` in coordinates: the tensor product of the one-site coordinates. -/
theorem exists_blend_conjWeyl {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {R : Finset V}
    (w w' : R → Fin q × Fin q) : ∃ c : (V → NoiseIndex q) → ℂ, DependsOn c R ∧
      (∀ z, ‖c z‖ ≤ (Fintype.card (NoiseIndex q) * (6 / t ^ 2)) ^ #R) ∧
      conjWeyl w w' = blend t R c := by
  have hn : (Fintype.card (NoiseIndex q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- one-site coordinates, trivial off `R`
  have hsite : ∀ x : V, ∃ ψ : NoiseIndex q → ℂ, (x ∉ R → ψ = fun _ => 1) ∧
      (∀ a, ‖ψ a‖ ≤ if x ∈ R then Fintype.card (NoiseIndex q) * (6 / t ^ 2) else 1) ∧
      ∀ i k j l, (if h : x ∈ R then siteWeyl (w ⟨x, h⟩) else 1) i k *
        star ((if h : x ∈ R then siteWeyl (w' ⟨x, h⟩) else 1) j l) =
        ∑ a, (Fintype.card (NoiseIndex q) : ℂ)⁻¹ * ψ a * ((if x ∈ R then noiseK t a else 1) i k *
          star ((if x ∈ R then noiseK t a else 1) j l)) := fun x => by
    by_cases hx : x ∈ R
    · obtain ⟨g, hg, hF⟩ := exists_coord_noiseK h0 h1 (w ⟨x, hx⟩) (w' ⟨x, hx⟩)
      refine ⟨fun a => Fintype.card (NoiseIndex q) * g a, fun h => absurd hx h, fun a => ?_,
        fun i k j l => ?_⟩
      · rw [norm_mul, Complex.norm_natCast, if_pos hx]
        exact mul_le_mul_of_nonneg_left (hg a) (Nat.cast_nonneg _)
      · simp only [dif_pos hx, if_pos hx, inv_mul_cancel_left₀ hn, hF]
    · refine ⟨fun _ => 1, fun _ => rfl, fun a => by rw [if_neg hx, norm_one], fun i k j l => ?_⟩
      simp only [dif_neg hx, if_neg hx, mul_one]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hn]
  choose ψ hψ1 hψ2 hψ3 using hsite
  refine ⟨fun z => ∏ x, ψ x (z x), fun z z' hz => prod_congr rfl fun x _ => ?_, fun z => ?_, ?_⟩
  · by_cases hx : x ∈ R
    · rw [hz x hx]
    · rw [hψ1 x hx]
  · rw [norm_prod]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => hψ2 x (z x)).trans_eq ?_
    rw [prod_ite_mem, univ_inter, prod_const]
  · refine LinearMap.ext fun X => ?_
    have key : ∀ i k j l, weyl w i k * star (weyl w' j l) =
        (Fintype.card (V → NoiseIndex q) : ℂ)⁻¹ * ∑ z : V → NoiseIndex q, (∏ x, ψ x (z x)) *
          (noiseOn t R z i k * star (noiseOn t R z j l)) := fun i k j l => by
      simp only [weyl_eq_productOp, noiseOn, productOp_apply, star_prod, ← prod_mul_distrib, hψ3]
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [mul_assoc]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
    ext i j
    rw [conjPair_apply, blend_apply, mul_mul_conjTranspose_entry, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    simp only [key, Matrix.smul_apply, mul_mul_conjTranspose_entry, smul_eq_mul, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring

end LocalStability

/-- The constant `C` of Lemma 24. It depends only on `q`. -/
def stabilityConst (q : ℕ) [NeZero q] : ℝ := 6 * (q : ℝ) ^ 4 * Fintype.card (NoiseIndex q)

theorem one_le_stabilityConst (q : ℕ) [NeZero q] : 1 ≤ stabilityConst q := by
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos q))
  have h2 : (1 : ℝ) ≤ Fintype.card (NoiseIndex q) := Nat.one_le_cast.mpr Fintype.card_pos
  unfold stabilityConst
  nlinarith

namespace LocalStability

/-- Coordinates of a local map, with complex coefficients. -/
theorem exists_blend_complex {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {R : Finset V}
    {Λ : Module.End ℂ (Op V q)} (hΛ : LocalMap R Λ) :
    ∃ c : (V → NoiseIndex q) → ℂ, DependsOn c R ∧
      (∀ ε, MapNormLE Λ ε → ∀ z, ‖c z‖ ≤ (stabilityConst q / t ^ 2) ^ #R * ε) ∧ Λ = blend t R c := by
  obtain ⟨a, ha, hΛ⟩ := hΛ.exists_weyl
  choose c hc1 hc2 hc3 using fun w : (R → Fin q × Fin q) × (R → Fin q × Fin q) =>
    exists_blend_conjWeyl h0 h1 w.1 w.2
  refine ⟨fun z => ∑ w, a w.1 w.2 * c w z, fun z z' hz => sum_congr rfl fun w _ => ?_,
    fun ε hε z => ?_, ?_⟩
  · rw [hc1 w hz]
  · have hcard : Fintype.card ((R → Fin q × Fin q) × (R → Fin q × Fin q)) = (q ^ 4) ^ #R := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      rw [← mul_pow]
      congr 1
      ring
    have h2 : ∀ w ∈ (univ : Finset ((R → Fin q × Fin q) × (R → Fin q × Fin q))),
        ‖a w.1 w.2 * c w z‖ ≤ ε * (Fintype.card (NoiseIndex q) * (6 / t ^ 2)) ^ #R := fun w _ => by
      rw [norm_mul]
      exact mul_le_mul (ha ε hε _ _) (hc2 w z) (norm_nonneg _) hε.nonneg
    refine (norm_sum_le_of_le _ h2).trans_eq ?_
    rw [sum_const, card_univ, hcard, nsmul_eq_mul, stabilityConst]
    push_cast
    rw [mul_left_comm, ← mul_pow, mul_comm]
    congr 2
    ring
  · rw [hΛ, blend_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun w _ => sum_congr rfl fun w' _ => by rw [← hc3]

/-- **Eq. (414)** on several sites. A Hermiticity-preserving map that is local on `R` is a real
combination of the congruence maps, with coefficients at most `(C t⁻²)^|R|` times its norm. -/
theorem exists_blend {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) {R : Finset V}
    {Λ : Module.End ℂ (Op V q)} (hΛ : LocalMap R Λ) (hH : HermMap Λ) :
    ∃ c : (V → NoiseIndex q) → ℝ, DependsOn c R ∧
      (∀ ε, MapNormLE Λ ε → ∀ z, |c z| ≤ (stabilityConst q / t ^ 2) ^ #R * ε) ∧
      Λ = blend t R fun z => (c z : ℂ) := by
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_blend_complex h0 h1 hΛ
  refine ⟨fun z => (c z).re, fun z z' hz => congrArg Complex.re (hc1 hz),
    fun ε hε z => (Complex.abs_re_le_norm _).trans (hc2 ε hε z), ?_⟩
  refine LinearMap.ext fun X => ?_
  have h2 : Λ X = blend t R (fun z => star (c z)) X := by
    rw [← blend_conjTranspose, ← hc3, hH, conjTranspose_conjTranspose]
  have h3 : blend t R c X = Λ X := by rw [← hc3]
  have h4 : blend t R (fun z => ((c z).re : ℂ)) X =
      (2 : ℂ)⁻¹ • (blend t R c X + blend t R (fun z => star (c z)) X) := by
    simp only [blend_apply]
    rw [← smul_add, ← sum_add_distrib, smul_comm (2 : ℂ)⁻¹]
    congr 1
    rw [smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← add_smul, smul_smul, Complex.star_def, Complex.add_conj]
    congr 1
    push_cast
    ring
  rw [h4, h3, ← h2, ← two_smul ℂ (Λ X), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end LocalStability

end Noise

/-! ### The expansion over connected clusters -/

section Expansion
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace LocalStability

omit [NeZero q] in
theorem _root_.GibbsDepth.LocalMap.list_prod {S : Finset V} {l : List (Module.End ℂ (Op V q))}
    (h : ∀ Λ ∈ l, LocalMap S Λ) : LocalMap S l.prod :=
  List.prod_induction (LocalMap S) (fun _ _ => LocalMap.mul) (LocalMap.one S) h

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem _root_.GibbsDepth.HermMap.list_prod {l : List (Module.End ℂ (Op V q))}
    (h : ∀ Λ ∈ l, HermMap Λ) : HermMap l.prod :=
  List.prod_induction HermMap (fun _ _ => HermMap.mul) HermMap.one h

omit [NeZero q] in
theorem _root_.GibbsDepth.MapNormLE.list_prod {κ : Type*} {f : κ → Module.End ℂ (Op V q)} {n : κ → ℝ}
    (l : List κ) (h : ∀ o ∈ l, MapNormLE (f o) (n o)) (hn : ∀ o ∈ l, 0 ≤ n o) :
    MapNormLE (l.map f).prod (l.map n).prod := by
  induction l with
  | nil => exact MapNormLE.one
  | cons o l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h o (by simp)).mul (ih (fun o ho => h o (by simp [ho])) fun o ho => hn o (by simp [ho]))
      (hn o (by simp))

/-- The union of the supports of a set of indices. -/
def region (S : ι → Finset V) (A : Finset ι) : Finset V := A.biUnion S

/-- The product of the selected perturbations, with the average map on their region only. -/
def cluster (S : ι → Finset V) (Λ : ι → Module.End ℂ (Op V q)) (t : ℝ) (l : List (Option ι))
    (A : Finset ι) : Module.End ℂ (Op V q) :=
  (l.map (pick Λ A (blend t (region S A) fun _ => 1))).prod

variable {S : ι → Finset V} {Λ : ι → Module.End ℂ (Op V q)} {t ε : ℝ} {l : List (Option ι)}
  {A B : Finset ι}

omit [Fintype ι] in
theorem localMap_pick (hloc : ∀ i, LocalMap (S i) (Λ i)) (A : Finset ι) (o : Option ι) :
    LocalMap (region S A) (pick Λ A (blend t (region S A) fun _ => 1) o) := by
  cases o with
  | none => exact localMap_blend _ _ _
  | some i =>
    simp only [pick, Option.elim_some]
    split_ifs with h
    · exact (hloc i).mono (subset_biUnion_of_mem S h)
    · exact LocalMap.one _

omit [Fintype ι] in
theorem localMap_cluster (hloc : ∀ i, LocalMap (S i) (Λ i)) (A : Finset ι) :
    LocalMap (region S A) (cluster S Λ t l A) := by
  refine LocalMap.list_prod fun M hM => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp hM
  exact localMap_pick hloc A o

omit [Fintype ι] in
theorem hermMap_cluster (hherm : ∀ i, HermMap (Λ i)) (A : Finset ι) :
    HermMap (cluster S Λ t l A) := by
  refine HermMap.list_prod fun M hM => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp hM
  cases o with
  | none => exact hermMap_blend_one _ _
  | some i =>
    simp only [pick, Option.elim_some]
    split_ifs
    exacts [hherm i, HermMap.one]

theorem mapNormLE_cluster (hnorm : ∀ i, MapNormLE (Λ i) ε) (hl : l.Nodup) (hmem : ∀ o, o ∈ l)
    (A : Finset ι) : MapNormLE (cluster S Λ t l A) (ε ^ #A) := by
  let n : Option ι → ℝ := fun o => o.elim 1 fun i => if i ∈ A then ε else 1
  have h1 : (l.map n).prod = ε ^ #A := by
    rw [← List.prod_toFinset n hl, show l.toFinset = univ from eq_univ_iff_forall.mpr fun o => by
      simpa using hmem o, Fintype.prod_option]
    simp [prod_ite_mem]
  rw [← h1]
  refine MapNormLE.list_prod l (fun o _ => ?_) fun o _ => ?_
  · cases o with
    | none => exact mapNormLE_blend_one _ _
    | some i =>
      simp only [pick, n, Option.elim_some]
      split_ifs
      exacts [hnorm i, MapNormLE.one]
  · cases o with
    | none => exact zero_le_one
    | some i =>
      simp only [n, Option.elim_some]
      split_ifs
      exacts [(hnorm i).nonneg, zero_le_one]

omit [Fintype V] [Fintype ι] in
theorem region_union (S : ι → Finset V) (A B : Finset ι) :
    region S (A ∪ B) = region S A ∪ region S B := union_biUnion

omit [Fintype V] [DecidableEq V] in
theorem dependsOn_one (R : Set V) : DependsOn (fun _ : V → NoiseIndex q => (1 : ℂ)) R :=
  fun _ _ _ => rfl

omit [Fintype ι] in
/-- Clusters on disjoint regions factor. -/
theorem cluster_union (hloc : ∀ i, LocalMap (S i) (Λ i)) (hAB : Disjoint A B)
    (hR : Disjoint (region S A) (region S B)) :
    cluster S Λ t l (A ∪ B) = cluster S Λ t l A * cluster S Λ t l B := by
  rw [cluster, cluster, cluster, ← prod_map_mul_of_commute]
  · refine congrArg List.prod (List.map_congr_left fun o _ => ?_)
    cases o with
    | none =>
      simp only [pick, Option.elim_none]
      rw [blend_mul t hR (dependsOn_one _) (dependsOn_one _), region_union]
      simp only [mul_one]
    | some i =>
      simp only [pick, Option.elim_some, mem_union]
      by_cases hA : i ∈ A
      · simp [hA, disjoint_left.mp hAB hA]
      · simp [hA]
  · exact fun a b => (localMap_pick hloc B a).commute (localMap_pick hloc A b) hR.symm

omit [Fintype ι] in
/-- The part of the average map off the region of the perturbations splits off. -/
theorem prod_pick_eq (hloc : ∀ i, LocalMap (S i) (Λ i)) (hl : l.Nodup) (hmem : none ∈ l)
    (A : Finset ι) : (l.map (pick Λ A (noiseMap t))).prod =
      cluster S Λ t l A * blend t (region S A)ᶜ fun _ => 1 := by
  let N : Module.End ℂ (Op V q) := blend t (region S A)ᶜ fun _ => 1
  have h1 : (l.map fun o : Option ι => o.elim N fun _ => 1).prod = N := prod_map_elim_one N hl hmem
  change _ = _ * N
  conv_rhs => rw [← h1]
  rw [cluster, ← prod_map_mul_of_commute]
  · refine congrArg List.prod (List.map_congr_left fun o _ => ?_)
    cases o with
    | none =>
      simp only [pick, Option.elim_none]
      rw [blend_mul t disjoint_compl_right (dependsOn_one _) (dependsOn_one _), union_compl,
        noiseMap_eq_blend]
      simp only [mul_one]
    | some i => simp only [pick, Option.elim_some, mul_one]
  · intro a b
    refine LocalMap.commute (S := (region S A)ᶜ) ?_ (localMap_pick hloc A b) disjoint_compl_left
    cases a with
    | none => exact localMap_blend _ _ _
    | some i => exact LocalMap.one _

/-- The overlap graph: two indices are joined if their supports meet. -/
def overlap (S : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ¬ Disjoint (S i) (S j)
  symm _ _ h := ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (S : ι → Finset V) : DecidableRel (overlap S).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ Disjoint (S i) (S j)))

omit [Fintype V] in
theorem degree_overlap_le {d : ℕ} (h : ∀ i, #{j | ¬ Disjoint (S i) (S j)} ≤ d) (i : ι) :
    (overlap S).degree i ≤ d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card fun j hj => ?_).trans (h i)
  rw [SimpleGraph.mem_neighborFinset] at hj
  exact mem_filter.mpr ⟨mem_univ j, hj.2⟩

omit [Fintype V] [Fintype ι] in
/-- Different members of a compatible collection live on disjoint regions. -/
theorem disjoint_region_of_compatible {P : Finset (Finset ι)} {B : Finset ι} (hB : B ∉ P)
    (hP : Compatible (overlap S) (insert B P)) :
    Disjoint B (P.biUnion id) ∧ Disjoint (region S B) (region S (P.biUnion id)) := by
  have h : ∀ T ∈ P, Disjoint B T ∧ ∀ i ∈ B, ∀ j ∈ T, ¬ (overlap S).Adj i j := fun T hT =>
    hP.2 B (mem_insert_self _ _) T (mem_insert_of_mem hT) fun h => hB (h ▸ hT)
  refine ⟨(disjoint_biUnion_right _ _ _).mpr fun T hT => (h T hT).1, ?_⟩
  rw [region, region, disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  intro j hj
  obtain ⟨T, hT, hjT⟩ := mem_biUnion.mp hj
  by_contra hd
  exact (h T hT).2 i hi j hjT ⟨fun hij => disjoint_left.mp (h T hT).1 hi (hij ▸ hjT), hd⟩

omit [Fintype ι] in
/-- The coefficients of a product of clusters are the products of the coefficients. -/
theorem cluster_biUnion (hloc : ∀ i, LocalMap (S i) (Λ i)) (hl : l.Nodup) (hmem : none ∈ l)
    {c : Finset ι → (V → NoiseIndex q) → ℝ} (hc1 : ∀ A, DependsOn (c A) (region S A : Finset V))
    (hc2 : ∀ A, cluster S Λ t l A = blend t (region S A) fun z => (c A z : ℂ))
    (P : Finset (Finset ι)) (hP : Compatible (overlap S) P) :
    cluster S Λ t l (P.biUnion id) =
      blend t (region S (P.biUnion id)) fun z => ∏ A ∈ P, (c A z : ℂ) := by
  induction P using Finset.induction_on with
  | empty =>
    have h1 : region S ((∅ : Finset (Finset ι)).biUnion id) = ∅ := by simp [region]
    simp only [cluster, h1, prod_empty]
    refine (congrArg List.prod (List.map_congr_left fun o _ => ?_)).trans
      (prod_map_elim_one _ hl hmem)
    cases o with
    | none => rfl
    | some i => simp [pick]
  | insert B P hB ih =>
    obtain ⟨hd1, hd2⟩ := disjoint_region_of_compatible hB hP
    have h1 : DependsOn (fun z => ∏ A ∈ P, (c A z : ℂ)) (region S (P.biUnion id) : Finset V) := by
      intro z z' hz
      refine prod_congr rfl fun A hA => congrArg _ (hc1 A fun x hx => hz x ?_)
      exact biUnion_subset_biUnion_of_subset_left S (subset_biUnion_of_mem id hA) hx
    rw [biUnion_insert, id, cluster_union hloc hd1 hd2, ih (hP.mono (subset_insert _ _)), hc2,
      blend_mul t hd2 (fun z z' hz => congrArg _ (hc1 B hz)) h1, region_union]
    simp only [prod_insert hB]

/-- The complete expansion of the ordered product, with the polymer sums of Lemma 3 as
coefficients. -/
theorem prod_eq_blend_polymerSum (hloc : ∀ i, LocalMap (S i) (Λ i)) (hl : l.Nodup)
    (hmem : ∀ o, o ∈ l) {c : Finset ι → (V → NoiseIndex q) → ℝ}
    (hc1 : ∀ A, DependsOn (c A) (region S A : Finset V))
    (hc2 : ∀ A, cluster S Λ t l A = blend t (region S A) fun z => (c A z : ℂ)) :
    (l.map fun o => o.elim (noiseMap t) fun i => 1 + Λ i).prod =
      blend t univ fun z => (polymerSum (overlap S) (fun A => c A z) univ : ℂ) := by
  have h1 : ({i | some i ∈ l} : Finset ι) = univ := by
    ext i; simp [hmem]
  have h2 : ∀ P ∈ polymers (overlap S) (univ : Finset ι),
      (l.map (pick Λ (P.biUnion id) (noiseMap t))).prod =
        blend t univ fun z => ∏ A ∈ P, (c A z : ℂ) := fun P hP => by
    have hP' := (mem_polymers.mp hP).2
    have h3 : DependsOn (fun z => ∏ A ∈ P, (c A z : ℂ)) (region S (P.biUnion id) : Finset V) := by
      intro z z' hz
      refine prod_congr rfl fun A hA => congrArg _ (hc1 A fun x hx => hz x ?_)
      exact biUnion_subset_biUnion_of_subset_left S (subset_biUnion_of_mem id hA) hx
    rw [prod_pick_eq hloc hl (hmem none), cluster_biUnion hloc hl (hmem none) hc1 hc2 P hP',
      blend_mul t disjoint_compl_right h3 (dependsOn_one _), union_compl]
    simp only [mul_one]
  rw [prod_map_one_add Λ (noiseMap t) l hl, h1, sum_powerset_eq_sum_polymers (overlap S),
    sum_congr rfl h2]
  have h4 := blend_sum t univ (polymers (overlap S) (univ : Finset ι)) (fun _ => 1)
    fun P (z : V → NoiseIndex q) => ∏ A ∈ P, (c A z : ℂ)
  simp only [one_mul, one_smul] at h4
  rw [← h4]
  congr 1
  funext z
  rw [polymerSum_eq]
  push_cast
  rfl

/-- Lemma 24 for an indexed family of perturbations. The list `l` fixes the order of the factors
`1 + Λ i`, and its entry `none` is the place of the average map. -/
theorem stability_indexed (h0 : 0 < t) (h1 : t ≤ 1) (hloc : ∀ i, LocalMap (S i) (Λ i))
    (hherm : ∀ i, HermMap (Λ i)) (hnorm : ∀ i, MapNormLE (Λ i) ε) {s d : ℕ}
    (hs : ∀ i, #(S i) ≤ s) (hd : 2 ≤ d) (hdeg : ∀ i, #{j | ¬ Disjoint (S i) (S j)} ≤ d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * ε ≤ 1 / (1000 * d)) (hl : l.Nodup)
    (hmem : ∀ o, o ∈ l) : ∃ w : (V → NoiseIndex q) → ℝ, (∀ z, 0 < w z) ∧
      (l.map fun o => o.elim (noiseMap t) fun i => 1 + Λ i).prod =
        ∑ z, (w z : ℂ) • conjPair (noiseAll t z) (noiseAll t z) := by
  choose c hc1 hc3 hc2 using fun A : Finset ι =>
    exists_blend h0 h1 (localMap_cluster (t := t) (l := l) hloc A) (hermMap_cluster hherm A)
  set B : ℝ := stabilityConst q / t ^ 2 with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ h0.le h1).trans (one_le_stabilityConst q)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set lam : ℝ := 1 / (1000 * d) with hlam
  have hlam0 : 0 < lam := by positivity
  -- the bound of Eq. (415)
  have hbound : ∀ z A, |c A z| ≤ lam ^ #A := fun z A => by
    refine (hc3 A _ (mapNormLE_cluster hnorm hl hmem A) z).trans ?_
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [region]
    · have hε : 0 ≤ ε := (hnorm i).nonneg
      have hcard : #(region S A) ≤ s * #A := by
        rw [mul_comm]
        exact card_biUnion_le_card_mul _ _ _ fun j _ => hs j
      calc B ^ #(region S A) * ε ^ #A ≤ B ^ (s * #A) * ε ^ #A :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hcard) (pow_nonneg hε _)
        _ = (B ^ s * ε) ^ #A := by rw [mul_pow, pow_mul]
        _ ≤ lam ^ #A := pow_le_pow_left₀ (mul_nonneg (by positivity) hε) hsmall _
  have hN : (0 : ℝ) < Fintype.card (V → NoiseIndex q) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun z => (Fintype.card (V → NoiseIndex q) : ℝ)⁻¹ *
    polymerSum (overlap S) (fun A => c A z) univ, fun z => mul_pos (inv_pos.mpr hN)
      (polymerSum_pos' _ hd (degree_overlap_le hdeg) hlam0 le_rfl (hbound z) _), ?_⟩
  rw [prod_eq_blend_polymerSum hloc hl hmem hc1 hc2]
  simp only [blend, noiseOn_univ, smul_sum, smul_smul]
  refine sum_congr rfl fun z _ => ?_
  push_cast
  rfl

end LocalStability

end Expansion

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-! ### The average map is unital, trace preserving and a contraction -/

theorem noiseMap_one (t : ℝ) : noiseMap t (1 : Op V q) = 1 := by
  have h := LocalStability.sum_noiseOn_mul_conjTranspose (V := V) (q := q) t univ
  simp only [LocalStability.noiseOn_univ] at h
  simp only [noiseMap_apply, Matrix.mul_one, h]
  rw [smul_smul, inv_mul_cancel₀ LocalStability.card_ne_zero, one_smul]

theorem trace_noiseMap (t : ℝ) (X : Op V q) : trace (noiseMap t X) = trace X := by
  have h : ∀ z : V → NoiseIndex q, trace (noiseAll t z * X * (noiseAll t z)ᴴ) =
      trace ((noiseAll t z)ᴴ * noiseAll t z * X) := fun z => by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  rw [noiseMap_apply, trace_smul, trace_sum, sum_congr rfl fun z _ => h z, ← trace_sum,
    ← Matrix.sum_mul, LocalStability.sum_conjTranspose_mul_noiseAll, smul_mul_assoc, Matrix.one_mul,
    trace_smul, smul_smul, inv_mul_cancel₀ LocalStability.card_ne_zero, one_smul]

theorem norm_noiseMap_le (t : ℝ) (X : Op V q) : ‖noiseMap t X‖ ≤ ‖X‖ := by
  rw [LocalStability.noiseMap_eq_blend]
  exact (LocalStability.mapNormLE_blend_one t univ X).trans_eq (one_mul _)

/-! ### Lemma 24 -/

/-- The ordered composition `∏ (id + Λ)` over a list of pairs `(S, Λ)`. The last factor of the list
acts first. -/
def perturbProd (L : List (Finset V × (Op V q →ₗ[ℂ] Op V q))) : Op V q →ₗ[ℂ] Op V q :=
  (L.map fun p => (1 : Module.End ℂ (Op V q)) + p.2).prod

/-- The hypotheses of Lemma 24 on a list of pairs `(S, Λ)`. Each `Λ` is local on `S`, preserves
Hermiticity and has norm at most `ε`. Each `S` has at most `s` sites and meets at most `d` of the
supports in the list, counted with multiplicity. -/
structure WeakPerturbations (L : List (Finset V × (Op V q →ₗ[ℂ] Op V q))) (ε : ℝ) (s d : ℕ) : Prop where
  localOn : ∀ p ∈ L, LocalMap p.1 p.2
  herm : ∀ p ∈ L, HermMap p.2
  norm : ∀ p ∈ L, MapNormLE p.2 ε
  card : ∀ p ∈ L, #p.1 ≤ s
  overlaps : ∀ p ∈ L, L.countP (fun p' => ¬ Disjoint p.1 p'.1) ≤ d

namespace LocalStability

theorem map_get_finRange {α β : Type*} (L : List α) (g : α → β) :
    (List.finRange L.length).map (fun i => g (L.get i)) = L.map g := by
  conv_rhs => rw [← List.ofFn_get L, List.ofFn_eq_map, List.map_map]
  rfl

theorem card_filter_get {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] :
    #{i : Fin L.length | P (L.get i)} = L.countP P := by
  conv_rhs => rw [← List.ofFn_get L, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rfl

end LocalStability

open LocalStability in
/-- **Lemma 24 (stability under local perturbations).** The average map `E`, composed on both sides
with ordered products of weak local perturbations `id + Λ`, is a combination with strictly positive
weights of the congruence maps `X ↦ K_z X K_zᴴ` with the product matrices `K_z = ⊗_x K_{z_x}`. The
constant `stabilityConst q` depends only on `q`. Either list may be empty. -/
theorem local_stability {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    {L₁ L₂ : List (Finset V × (Op V q →ₗ[ℂ] Op V q))} {ε : ℝ} {s d : ℕ} (hd : 2 ≤ d)
    (hL : WeakPerturbations (L₁ ++ L₂) ε s d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * ε ≤ 1 / (1000 * d)) :
    ∃ w : (V → NoiseIndex q) → ℝ, (∀ z, 0 < w z) ∧
      ∀ X : Op V q, perturbProd L₁ (noiseMap t (perturbProd L₂ X)) =
        ∑ z, (w z : ℂ) • (noiseAll t z * X * (noiseAll t z)ᴴ) := by
  classical
  let ι := Fin L₁.length ⊕ Fin L₂.length
  let P : ι → Finset V × (Op V q →ₗ[ℂ] Op V q) := Sum.elim L₁.get L₂.get
  have hP : ∀ i, P i ∈ L₁ ++ L₂ := fun i => by
    rcases i with i | i
    · exact List.mem_append_left _ (L₁.get_mem i)
    · exact List.mem_append_right _ (L₂.get_mem i)
  let l : List (Option ι) := (List.finRange L₁.length).map (some ∘ Sum.inl) ++
    none :: (List.finRange L₂.length).map (some ∘ Sum.inr)
  have hl : l.Nodup := by
    refine List.Nodup.append ((List.nodup_finRange _).map fun i j h => by simpa using h) ?_ ?_
    · refine List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange _).map fun i j h => by simpa using h⟩
    · intro o ho ho'
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
      simp at ho'
  have hmem : ∀ o, o ∈ l := fun o => by
    rcases o with _ | i | i <;> simp [l]
  have hdeg : ∀ i, #{j : ι | ¬ Disjoint (P i).1 (P j).1} ≤ d := fun i => by
    refine le_trans (le_of_eq ?_) (hL.overlaps (P i) (hP i))
    rw [List.countP_append, ← card_filter_get L₁, ← card_filter_get L₂, card_filter,
      Fintype.sum_sum_type, card_filter, card_filter]
    rfl
  obtain ⟨w, hw, h⟩ := stability_indexed (S := fun i => (P i).1) (Λ := fun i => (P i).2) (ε := ε)
    (s := s) h0 h1 (fun i => hL.localOn _ (hP i)) (fun i => hL.herm _ (hP i))
    (fun i => hL.norm _ (hP i)) (fun i => hL.card _ (hP i)) hd hdeg hsmall hl hmem
  refine ⟨w, hw, fun X => ?_⟩
  have h2 : (l.map fun o => o.elim (noiseMap t) fun i => (1 : Module.End ℂ (Op V q)) + (P i).2).prod =
      perturbProd L₁ * (noiseMap t * perturbProd L₂) := by
    simp only [l, List.map_append, List.map_cons, List.map_map, List.prod_append, List.prod_cons]
    congr 1
    · exact congrArg List.prod (map_get_finRange L₁ fun p => (1 : Module.End ℂ (Op V q)) + p.2)
    · congr 1
      exact congrArg List.prod (map_get_finRange L₂ fun p => (1 : Module.End ℂ (Op V q)) + p.2)
  have h3 := LinearMap.congr_fun (h2.symm.trans h) X
  simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, conjPair_apply] using h3

/-- **Lemma 24** with the order of quantifiers made explicit: the constant depends only on `q`. -/
theorem exists_local_stability (q : ℕ) [NeZero q] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (t : ℝ), 0 < t → t ≤ 1 →
    ∀ (L₁ L₂ : List (Finset V × (Op V q →ₗ[ℂ] Op V q))) (ε : ℝ) (s d : ℕ), 2 ≤ d →
      WeakPerturbations (L₁ ++ L₂) ε s d → (C / t ^ 2) ^ s * ε ≤ 1 / (1000 * d) →
      ∃ w : (V → NoiseIndex q) → ℝ, (∀ z, 0 < w z) ∧
        ∀ X : Op V q, perturbProd L₁ (noiseMap t (perturbProd L₂ X)) =
          ∑ z, (w z : ℂ) • (noiseAll t z * X * (noiseAll t z)ᴴ) :=
  ⟨stabilityConst q, one_le_stabilityConst q, fun _ _ _ _ h0 h1 _ _ _ _ _ hd hL hsmall =>
    local_stability h0 h1 hd hL hsmall⟩

end Main

/-! ### The cancellation of Eqs. (416)-(417) -/

section Restore
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

open LocalStability in
/-- **Eqs. (416)-(417).** Let `∑ c_z X_z = 1`, and let `Y_z` be operators from which the ordered
products `∏ (id + Λ)` over the lists `L₂ z` recover `X_z`. (In Eq. (416), `Y_z = N_z(X_z)` and
`N_z⁻¹` is this product.) Then the branches `Y_z`, multiplied by the product matrices `K_y`, have a
positive combination equal to `∏ (id + Λ) 1` over the common list `L₁`, so to the identity if `L₁`
is empty. -/
theorem noise_cancellation [NeZero q] {κ : Type*} [Fintype κ] {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    {c : κ → ℝ} {X Y : κ → Op V q} (hX : ∑ z, (c z : ℂ) • X z = 1)
    (L₁ : List (Finset V × (Op V q →ₗ[ℂ] Op V q)))
    {L₂ : κ → List (Finset V × (Op V q →ₗ[ℂ] Op V q))}
    (hY : ∀ z, perturbProd (L₂ z) (Y z) = X z) {ε : ℝ} {s d : ℕ} (hd : 2 ≤ d)
    (hL : ∀ z, WeakPerturbations (L₁ ++ L₂ z) ε s d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * ε ≤ 1 / (1000 * d)) :
    ∃ w : κ → (V → NoiseIndex q) → ℝ, (∀ z y, 0 < w z y) ∧
      ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) • (noiseAll t y * Y z * (noiseAll t y)ᴴ) =
        perturbProd L₁ 1 := by
  choose w hw h using fun z => local_stability h0 h1 hd (hL z) hsmall
  refine ⟨w, hw, ?_⟩
  have h2 : ∀ z, ∑ y, ((c z * w z y : ℝ) : ℂ) • (noiseAll t y * Y z * (noiseAll t y)ᴴ) =
      (c z : ℂ) • perturbProd L₁ (noiseMap t (X z)) := fun z => by
    rw [← hY z, h z, smul_sum]
    exact sum_congr rfl fun y _ => by rw [Complex.ofReal_mul, SemigroupAction.mul_smul]
  rw [sum_congr rfl fun z _ => h2 z, ← noiseMap_one t, ← hX]
  simp only [map_sum, map_smul]

/-! ### The product noise of Lemma 25 and its inverse -/

/-- The noise `X ↦ (1 - δ) X + δ (Tr_x X ⊗ 1/q)` at the site `x`. -/
def siteNoise (δ : ℝ) (x : V) : Op V q →ₗ[ℂ] Op V q :=
  ((1 - δ : ℝ) : ℂ) • LinearMap.id + (δ : ℂ) • expect {x}

/-- The product `D` of the noises at all sites, Eq. (418). -/
def inputNoise (δ : ℝ) : Op V q →ₗ[ℂ] Op V q :=
  ((univ : Finset V).toList.map fun x => (siteNoise δ x : Module.End ℂ (Op V q))).prod

namespace LocalStability

theorem productOp_update_apply (x : V) (p : V → Matrix (Fin q) (Fin q) ℂ)
    (M : Matrix (Fin q) (Fin q) ℂ) (i j : Word V q) :
    productOp (Function.update p x M) i j =
      M (i x) (j x) * ∏ y ∈ univ.erase x, p y (i y) (j y) := by
  rw [productOp_apply, ← mul_prod_erase _ _ (mem_univ x), Function.update_self]
  exact congrArg _ (prod_congr rfl fun y hy => by
    rw [Function.update_of_ne (ne_of_mem_erase hy)])

/-- The normalized partial trace of a product operator over one site. -/
theorem expect_productOp (x : V) (p : V → Matrix (Fin q) (Fin q) ℂ) :
    expect {x} (productOp p) = productOp (Function.update p x ((trace (p x) / q) • 1)) := by
  ext i j
  have h1 : ∀ w : ({x} : Finset V) → Fin q, productOp p (Function.updateFinset i {x} w)
      (Function.updateFinset j {x} w) = p x (w ⟨x, mem_singleton_self x⟩) (w ⟨x, mem_singleton_self x⟩) *
        ∏ y ∈ univ.erase x, p y (i y) (j y) := fun w => by
    rw [productOp_apply, ← mul_prod_erase _ _ (mem_univ x)]
    congr 1
    · simp [Function.updateFinset]
    · refine prod_congr rfl fun y hy => ?_
      simp [Function.updateFinset, ne_of_mem_erase hy]
  have h2 : ∑ w : ({x} : Finset V) → Fin q, p x (w ⟨x, mem_singleton_self x⟩)
      (w ⟨x, mem_singleton_self x⟩) = trace (p x) :=
    Fintype.sum_equiv (Equiv.funUnique ({x} : Finset V) (Fin q)) _ (fun a => p x a a) fun w => rfl
  have h3 : AgreeOn {x} i j ↔ i x = j x := by simp [AgreeOn]
  rw [expect_apply, productOp_update_apply, Matrix.smul_apply, one_apply]
  by_cases hij : i x = j x
  · rw [if_pos (h3.mpr hij), if_pos hij, sum_congr rfl fun w _ => h1 w, ← sum_mul, h2,
      card_singleton, pow_one, smul_eq_mul]
    ring
  · rw [if_neg fun h => hij (h3.mp h), if_neg hij, smul_zero, zero_mul]

theorem siteNoise_productOp (δ : ℝ) (x : V) (p : V → Matrix (Fin q) (Fin q) ℂ) :
    siteNoise δ x (productOp p) = productOp (Function.update p x
      (((1 - δ : ℝ) : ℂ) • p x + ((δ : ℂ) * (trace (p x) / q)) • 1)) := by
  simp only [siteNoise, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    expect_productOp]
  ext i j
  have h1 := productOp_update_apply x p (p x) i j
  rw [Function.update_eq_self] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, productOp_update_apply, h1, smul_eq_mul]
  ring

end LocalStability

/-- **Eq. (418).** The noise acts on a product input as `P ↦ (1 - δ) P + δ (Tr P) 1/q` at each site. -/
theorem inputNoise_productOp (δ : ℝ) (p : V → Matrix (Fin q) (Fin q) ℂ) :
    inputNoise δ (productOp p) = productOp fun x =>
      ((1 - δ : ℝ) : ℂ) • p x + ((δ : ℂ) * (trace (p x) / q)) • 1 := by
  have h : ∀ l : List V, l.Nodup →
      (l.map fun x => (siteNoise δ x : Module.End ℂ (Op V q))).prod (productOp p) =
        productOp fun x => if x ∈ l then
          ((1 - δ : ℝ) : ℂ) • p x + ((δ : ℂ) * (trace (p x) / q)) • 1 else p x := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx, hl'⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl',
        LocalStability.siteNoise_productOp]
      congr 1
      funext y
      rcases eq_or_ne y x with rfl | hy
      · simp [hx]
      · simp [hy]
  have h1 := h _ (nodup_toList (univ : Finset V))
  simpa only [mem_toList, mem_univ, if_true] using h1

/-- The map `δ/(1-δ) (id - expect {x})` that corrects the noise at `x`, conjugated with `G`. The
matrix `G'` stands for the inverse of `G`. -/
def noiseCorrection (δ : ℝ) (x : V) (G G' : Op V q) : Op V q →ₗ[ℂ] Op V q :=
  ((δ / (1 - δ) : ℝ) : ℂ) •
    ((conjPair G G : Module.End ℂ (Op V q)) * (1 - expect {x}) * conjPair G' G')

/-- The list of perturbations that undoes the noise behind a branch product. The correction at the
site `x` is conjugated with the part `G x` of the product in the cone of `x`. -/
def noiseCorrections (δ : ℝ) (cone : V → Finset V) (G G' : V → Op V q) :
    List (Finset V × (Op V q →ₗ[ℂ] Op V q)) :=
  (univ : Finset V).toList.map fun x => (cone x, noiseCorrection δ x (G x) (G' x))

namespace LocalStability

theorem expect_commute (x y : V) : Commute (expect {x} : Module.End ℂ (Op V q)) (expect {y}) :=
  LinearMap.ext fun X => expect_comm _ _ X

/-- The inverse of the one-site noise is `id + δ/(1-δ) (id - expect {x})`. -/
def undo (δ : ℝ) (x : V) : Module.End ℂ (Op V q) :=
  1 + ((δ / (1 - δ) : ℝ) : ℂ) • (1 - expect {x})

theorem undo_mul_siteNoise {δ : ℝ} (hδ : δ < 1) (x : V) :
    undo δ x * siteNoise δ x = (1 : Module.End ℂ (Op V q)) := by
  have h1 : (1 - δ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : ((δ / (1 - δ) : ℝ) : ℂ) * (1 - δ) = δ := by push_cast; field_simp
  refine LinearMap.ext fun X => ?_
  have h3 : expect {x} (siteNoise δ x X) = expect {x} X := by
    simp only [siteNoise, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
      map_smul, expect_expect, union_self]
    rw [← add_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, one_smul]
  have h4 : siteNoise δ x X - expect {x} X = (1 - δ : ℂ) • (X - expect {x} X) := by
    simp only [siteNoise, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    push_cast
    module
  rw [Module.End.mul_apply]
  simp only [undo, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, h3, h4]
  rw [smul_smul, h2]
  simp only [siteNoise, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  push_cast
  module

/-- Undoing the noise at all sites. -/
theorem prod_undo_inputNoise {δ : ℝ} (hδ : δ < 1) (P : Op V q) :
    ((univ : Finset V).toList.map (undo δ)).prod (inputNoise δ P) = P := by
  have hc : ∀ x y : V, Commute (siteNoise δ x : Module.End ℂ (Op V q)) (undo δ y) := fun x y => by
    have h : Commute (expect {x} : Module.End ℂ (Op V q)) (1 - expect {y}) :=
      (Commute.one_right _).sub_right (expect_commute x y)
    refine Commute.add_left (Commute.smul_left (Commute.one_left _) _) (Commute.smul_left ?_ _)
    exact (Commute.one_right _).add_right (h.smul_right _)
  have h := prod_map_mul_of_commute (univ : Finset V).toList (undo δ)
    (fun x => (siteNoise δ x : Module.End ℂ (Op V q))) hc
  simp only [undo_mul_siteNoise hδ] at h
  rw [inputNoise, ← Module.End.mul_apply, ← h]
  simp

/-- The conjugated correction at one site. -/
theorem conj_undo {δ : ℝ} {x : V} {R G G' F : Op V q} (hG : G' * G = 1) (hF : SupportedOn {x}ᶜ F)
    (hR : R = G * F) (Y : Op V q) :
    (1 + noiseCorrection δ x G G' : Module.End ℂ (Op V q)) (R * Y * Rᴴ) = R * undo δ x Y * Rᴴ := by
  have h1 : conjPair G' G' (R * Y * Rᴴ) = F * Y * Fᴴ := by
    rw [conjPair_apply, hR, conjTranspose_mul]
    calc G' * (G * F * Y * (Fᴴ * Gᴴ)) * G'ᴴ = (G' * G) * F * Y * Fᴴ * (G' * G)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = F * Y * Fᴴ := by rw [hG, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have h2 : expect {x} (F * Y * Fᴴ) = F * expect {x} Y * Fᴴ := expect_mul_mul hF hF.conjTranspose Y
  have h3 : ∀ W : Op V q, conjPair G G (F * W * Fᴴ) = R * W * Rᴴ := fun W => by
    rw [conjPair_apply, hR, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [noiseCorrection, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.one_apply, h1, h2, map_sub, h3, undo, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc]

end LocalStability

/-- The list `noiseCorrections` removes the noise behind `R`. -/
theorem perturbProd_noiseCorrections {δ : ℝ} (hδ : δ < 1) {cone : V → Finset V} {R : Op V q}
    {G G' F : V → Op V q} (hG : ∀ x, G' x * G x = 1) (hF : ∀ x, SupportedOn {x}ᶜ (F x))
    (hR : ∀ x, R = G x * F x) (P : Op V q) :
    perturbProd (noiseCorrections δ cone G G') (R * inputNoise δ P * Rᴴ) = R * P * Rᴴ := by
  have h : ∀ (l : List V) (Y : Op V q),
      (l.map fun x => (1 + noiseCorrection δ x (G x) (G' x) : Module.End ℂ (Op V q))).prod
        (R * Y * Rᴴ) = R * (l.map (LocalStability.undo δ)).prod Y * Rᴴ := by
    intro l Y
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih,
        LocalStability.conj_undo (hG x) (hF x) (hR x)]
      rfl
  have h1 := h (univ : Finset V).toList (inputNoise δ P)
  rw [LocalStability.prod_undo_inputNoise hδ] at h1
  rw [perturbProd, noiseCorrections, List.map_map]
  exact h1

namespace LocalStability

theorem localMap_noiseCorrection (δ : ℝ) {S : Finset V} {x : V} (hx : x ∈ S) {G G' : Op V q}
    (hG : SupportedOn S G) (hG' : SupportedOn S G') : LocalMap S (noiseCorrection δ x G G') :=
  LocalMap.smul (((localMap_conjPair hG hG).mul ((LocalMap.one S).sub
    ((localMap_expect {x}).mono (singleton_subset_iff.mpr hx)))).mul (localMap_conjPair hG' hG')) _

theorem hermMap_noiseCorrection (δ : ℝ) (x : V) (G G' : Op V q) :
    HermMap (noiseCorrection δ x G G') := fun X => by
  simp only [noiseCorrection, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sub_apply,
    Module.End.one_apply, hermMap_conjPair G' X]
  rw [expect_conjTranspose, ← conjTranspose_sub, hermMap_conjPair G, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]

theorem norm_conjPair_le (A B X : Op V q) : ‖conjPair A B X‖ ≤ ‖A‖ * ‖B‖ * ‖X‖ := by
  rw [conjPair_apply]
  calc ‖A * X * Bᴴ‖ ≤ ‖A‖ * ‖X‖ * ‖Bᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖A‖ * ‖B‖ * ‖X‖ := by rw [l2_opNorm_conjTranspose]; ring

theorem mapNormLE_noiseCorrection {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : V) {G G' : Op V q}
    {B : ℝ} (hB : ‖G‖ ^ 2 * ‖G'‖ ^ 2 ≤ B) :
    MapNormLE (noiseCorrection δ x G G') (2 * B * (δ / (1 - δ))) := fun X => by
  have hμ : 0 ≤ δ / (1 - δ) := div_nonneg hδ0 (by linarith)
  set Y := conjPair G' G' X with hY
  have h1 : ‖Y‖ ≤ ‖G'‖ * ‖G'‖ * ‖X‖ := norm_conjPair_le _ _ _
  have h2 : ‖Y - expect {x} Y‖ ≤ 2 * ‖Y‖ := by
    linarith [norm_sub_le Y (expect {x} Y), norm_expect_le {x} Y]
  have h3 := norm_conjPair_le G G (Y - expect {x} Y)
  have h4 : noiseCorrection δ x G G' X = ((δ / (1 - δ) : ℝ) : ℂ) • conjPair G G (Y - expect {x} Y) := rfl
  rw [h4, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
  have h5 : ‖conjPair G G (Y - expect {x} Y)‖ ≤ 2 * B * ‖X‖ := by
    have hG0 := mul_nonneg (norm_nonneg G) (norm_nonneg G)
    calc ‖conjPair G G (Y - expect {x} Y)‖ ≤ ‖G‖ * ‖G‖ * (2 * (‖G'‖ * ‖G'‖ * ‖X‖)) :=
          h3.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hG0)
      _ = 2 * (‖G‖ ^ 2 * ‖G'‖ ^ 2) * ‖X‖ := by ring
      _ ≤ 2 * B * ‖X‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB zero_le_two) (norm_nonneg _)
  calc _ ≤ δ / (1 - δ) * (2 * B * ‖X‖) := mul_le_mul_of_nonneg_left h5 hμ
    _ = 2 * B * (δ / (1 - δ)) * ‖X‖ := by ring

theorem countP_toList {α : Type*} (A : Finset α) (P : α → Prop) [DecidablePred P] :
    A.toList.countP P = #{a ∈ A | P a} := by
  rw [← Multiset.coe_countP, coe_toList, Multiset.countP_eq_card_filter]
  rfl

end LocalStability

open LocalStability in
/-- The corrections of the noise satisfy the hypotheses of Lemma 24. -/
theorem weakPerturbations_noiseCorrections {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {cone : V → Finset V}
    {G G' : V → Op V q} (hcone : ∀ x, x ∈ cone x) (hG : ∀ x, SupportedOn (cone x) (G x))
    (hG' : ∀ x, SupportedOn (cone x) (G' x)) {B : ℝ} (hB : ∀ x, ‖G x‖ ^ 2 * ‖G' x‖ ^ 2 ≤ B)
    {s d : ℕ} (hs : ∀ x, #(cone x) ≤ s) (hdeg : ∀ x, #{y | ¬ Disjoint (cone x) (cone y)} ≤ d) :
    WeakPerturbations (noiseCorrections δ cone G G') (2 * B * (δ / (1 - δ))) s d := by
  have hmem : ∀ p ∈ noiseCorrections δ cone G G',
      ∃ x, p = (cone x, noiseCorrection δ x (G x) (G' x)) := fun p hp => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨x, rfl⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := hmem p hp
  · exact localMap_noiseCorrection δ (hcone x) (hG x) (hG' x)
  · exact hermMap_noiseCorrection δ x _ _
  · exact mapNormLE_noiseCorrection hδ0 hδ1 x (hB x)
  · exact hs x
  · rw [noiseCorrections, List.countP_map]
    exact (countP_toList univ fun y => ¬ Disjoint (cone x) (cone y)).trans_le (hdeg x)

/-- **The cancellation in Lemma 25**, Eqs. (418)-(420). Let `∑ c_z R_z P_z R_zᴴ = 1`, and apply the
noise `D` of Eq. (418) to every input `P_z`. For each site `x` factor `R_z = G_{z,x} F_{z,x}`, where
`G_{z,x}` lives in a cone of at most `s` sites and `F_{z,x}` misses `x`. If the noise is weak
compared with `t^{2s}`, the noisy branches, multiplied by the product matrices `K_y` with
positive weights, still sum to the identity. -/
theorem noise_restored [NeZero q] {κ : Type*} [Fintype κ] {t δ : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c : κ → ℝ} {R P : κ → Op V q}
    (hsum : ∑ z, (c z : ℂ) • (R z * P z * (R z)ᴴ) = 1)
    {cone : κ → V → Finset V} {G G' F : κ → V → Op V q} (hcone : ∀ z x, x ∈ cone z x)
    (hG : ∀ z x, SupportedOn (cone z x) (G z x)) (hG' : ∀ z x, SupportedOn (cone z x) (G' z x))
    (hinv : ∀ z x, G' z x * G z x = 1) (hF : ∀ z x, SupportedOn {x}ᶜ (F z x))
    (hR : ∀ z x, R z = G z x * F z x) {B : ℝ} (hB : ∀ z x, ‖G z x‖ ^ 2 * ‖G' z x‖ ^ 2 ≤ B)
    {s d : ℕ} (hs : ∀ z x, #(cone z x) ≤ s) (hd : 2 ≤ d)
    (hdeg : ∀ z x, #{y | ¬ Disjoint (cone z x) (cone z y)} ≤ d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * (2 * B * (δ / (1 - δ))) ≤ 1 / (1000 * d)) :
    ∃ w : κ → (V → NoiseIndex q) → ℝ, (∀ z y, 0 < w z y) ∧
      ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
        (noiseAll t y * (R z * inputNoise δ (P z) * (R z)ᴴ) * (noiseAll t y)ᴴ) = 1 :=
  noise_cancellation h0 h1 hsum [] (L₂ := fun z => noiseCorrections δ (cone z) (G z) (G' z))
    (fun z => perturbProd_noiseCorrections hδ1 (hinv z) (hF z) (hR z) (P z)) hd
    (fun z => weakPerturbations_noiseCorrections hδ0 hδ1 (hcone z) (hG z) (hG' z) (hB z) (hs z)
      (hdeg z)) hsmall

end Restore

/-! ### Congruences on the outside, Section 19 -/

section Rounding
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **Eq. (417)** as an identity: if `∑ c_z X_z = 1` and `Y_z = N_z(X_z)` for invertible linear maps
`N_z`, then `∑ c_z (A_A ∘ E ∘ N_z⁻¹)(Y_z) = A_A(E(1)) = A Aᴴ`. -/
theorem sum_noiseMap_symm [NeZero q] {κ : Type*} [Fintype κ] (t : ℝ) {c : κ → ℝ} {X Y : κ → Op V q}
    (hX : ∑ z, (c z : ℂ) • X z = 1) (N : κ → Op V q ≃ₗ[ℂ] Op V q) (hY : ∀ z, Y z = N z (X z))
    (A : Op V q) : ∑ z, (c z : ℂ) • (A * noiseMap t ((N z).symm (Y z)) * Aᴴ) = A * Aᴴ := by
  have h : ∀ z, (c z : ℂ) • (A * noiseMap t ((N z).symm (Y z)) * Aᴴ) =
      conjPair A A (noiseMap t ((c z : ℂ) • X z)) := fun z => by
    rw [hY, LinearEquiv.symm_apply_apply, map_smul, map_smul, conjPair_apply]
  rw [sum_congr rfl fun z _ => h z, ← map_sum, ← map_sum, hX, noiseMap_one, conjPair_apply,
    Matrix.mul_one]

/-- The congruence maps of a list of local matrices, each written as `id + (A_M - id)`. -/
def conjChanges (L : List (Finset V × Op V q)) : List (Finset V × (Op V q →ₗ[ℂ] Op V q)) :=
  L.map fun p => (p.1, (conjPair p.2 p.2 : Module.End ℂ (Op V q)) - 1)

/-- The ordered composition of these maps is the congruence with the ordered product. -/
theorem perturbProd_conjChanges (L : List (Finset V × Op V q)) :
    perturbProd (conjChanges L) = conjPair (L.map Prod.snd).prod (L.map Prod.snd).prod := by
  rw [perturbProd, conjChanges, List.map_map]
  induction L with
  | nil => exact conjPair_one.symm
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, ← conjPair_mul]
    simp only [Function.comp, add_sub_cancel]

/-- Local matrices close to the identity give weak perturbations. -/
theorem weakPerturbations_conjChanges {L : List (Finset V × Op V q)} {a : ℝ} (ha : a ≤ 1) {s d : ℕ}
    (hL : ∀ p ∈ L, SupportedOn p.1 p.2 ∧ ‖p.2 - 1‖ ≤ a ∧ #p.1 ≤ s ∧
      L.countP (fun p' => ¬ Disjoint p.1 p'.1) ≤ d) :
    WeakPerturbations (conjChanges L) (3 * a) s d := by
  have hmem : ∀ r ∈ conjChanges L, ∃ p ∈ L,
      r = (p.1, (conjPair p.2 p.2 : Module.End ℂ (Op V q)) - 1) := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨p, hp, rfl⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩ <;>
    obtain ⟨p, hp, rfl⟩ := hmem r hr
  · exact (localMap_conjPair (hL p hp).1 (hL p hp).1).sub (LocalMap.one _)
  · intro X
    simp only [LinearMap.sub_apply, Module.End.one_apply, hermMap_conjPair p.2 X, conjTranspose_sub]
  · intro X
    have h1 := (hL p hp).2.1
    have h0 : 0 ≤ a := (norm_nonneg _).trans h1
    have e : ((conjPair p.2 p.2 : Module.End ℂ (Op V q)) - 1) X =
        conjPair (p.2 - 1) (p.2 - 1) X + ((p.2 - 1) * X + X * (p.2 - 1)ᴴ) := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, conjPair_apply, conjTranspose_sub,
        conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have h2 : ‖conjPair (p.2 - 1) (p.2 - 1) X‖ ≤ a * a * ‖X‖ :=
      (LocalStability.norm_conjPair_le _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h1 (norm_nonneg _) h0) (norm_nonneg _))
    have h3 : ‖(p.2 - 1) * X‖ ≤ a * ‖X‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have h4 : ‖X * (p.2 - 1)ᴴ‖ ≤ ‖X‖ * a := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rwa [l2_opNorm_conjTranspose]
    have h5 : a * a * ‖X‖ ≤ a * ‖X‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h0 ha) (norm_nonneg _)
    rw [e]
    linarith [norm_add_le (conjPair (p.2 - 1) (p.2 - 1) X) ((p.2 - 1) * X + X * (p.2 - 1)ᴴ),
      norm_add_le ((p.2 - 1) * X) (X * (p.2 - 1)ᴴ)]
  · exact (hL p hp).2.2.1
  · rw [conjChanges, List.countP_map]
    exact (hL p hp).2.2.2

/-- **Eq. (417) with a common congruence**, as used for the rounding of a common amplitude in
Section 19. The matrices `M_z` and `A` are ordered products of local matrices within `a` of the
identity, and `M_z Y_z M_zᴴ = X_z` with `∑ c_z X_z = 1`. -/
theorem noise_cancellation_congruence [NeZero q] {κ : Type*} [Fintype κ] {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) {c : κ → ℝ} {X Y : κ → Op V q} (hX : ∑ z, (c z : ℂ) • X z = 1)
    (A : List (Finset V × Op V q)) (M : κ → List (Finset V × Op V q))
    (hY : ∀ z, ((M z).map Prod.snd).prod * Y z * ((M z).map Prod.snd).prodᴴ = X z)
    {a : ℝ} (ha : a ≤ 1) {s d : ℕ} (hd : 2 ≤ d)
    (hL : ∀ z, ∀ p ∈ A ++ M z, SupportedOn p.1 p.2 ∧ ‖p.2 - 1‖ ≤ a ∧ #p.1 ≤ s ∧
      (A ++ M z).countP (fun p' => ¬ Disjoint p.1 p'.1) ≤ d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * (3 * a) ≤ 1 / (1000 * d)) :
    ∃ w : κ → (V → NoiseIndex q) → ℝ, (∀ z y, 0 < w z y) ∧
      ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) • (noiseAll t y * Y z * (noiseAll t y)ᴴ) =
        (A.map Prod.snd).prod * (A.map Prod.snd).prodᴴ := by
  obtain ⟨w, hw, h⟩ := noise_cancellation h0 h1 hX (conjChanges A) (L₂ := fun z => conjChanges (M z))
    (fun z => by rw [perturbProd_conjChanges, conjPair_apply, hY z]) hd
    (fun z => by
      have := weakPerturbations_conjChanges ha (hL z)
      rwa [conjChanges, List.map_append] at this) hsmall
  refine ⟨w, hw, h.trans ?_⟩
  rw [perturbProd_conjChanges, conjPair_apply, Matrix.mul_one]

end Rounding

/-! ### Groups of sites -/

section Groups
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

namespace LocalStability

/-- An operator that differs from the identity at one site only. -/
theorem productOp_single (x : V) (M : Matrix (Fin q) (Fin q) ℂ) :
    productOp (fun y => if y = x then M else 1) = embed {x} (M.submatrix
      (fun w : ({x} : Finset V) → Fin q => w ⟨x, mem_singleton_self x⟩)
      fun w => w ⟨x, mem_singleton_self x⟩) := by
  ext i j
  have h1 : productOp (fun y => if y = x then M else 1) i j =
      M (i x) (j x) * ∏ y ∈ univ.erase x, if i y = j y then 1 else 0 := by
    rw [productOp_apply, ← mul_prod_erase _ _ (mem_univ x), if_pos rfl]
    exact congrArg _ (prod_congr rfl fun y hy => by rw [if_neg (ne_of_mem_erase hy), one_apply])
  rw [h1, embed_apply, prod_ite_zero, prod_const_one]
  have h2 : (∀ y ∈ univ.erase x, i y = j y) ↔ AgreeOff {x} i j := by simp [AgreeOff]
  by_cases h : AgreeOff {x} i j
  · rw [if_pos (h2.mpr h), if_pos h, mul_one]
    rfl
  · rw [if_neg fun h' => h (h2.mp h'), if_neg h, mul_zero]

theorem norm_productOp_single_sub_one_le (x : V) (M : Matrix (Fin q) (Fin q) ℂ) :
    ‖productOp (fun y => if y = x then M else 1) - 1‖ ≤ ‖M - 1‖ := by
  have hinj : Function.Injective fun w : ({x} : Finset V) → Fin q => w ⟨x, mem_singleton_self x⟩ :=
    fun w w' h => funext fun y => by
      obtain ⟨y, hy⟩ := y
      obtain rfl := mem_singleton.mp hy
      exact h
  rw [productOp_single, ← map_one (embed (q := q) {x}), ← map_sub, ← submatrix_one _ hinj]
  refine (norm_embed_le _).trans ?_
  have e := congrFun (congrFun (submatrix_sub M (1 : Matrix (Fin q) (Fin q) ℂ))
    fun w : ({x} : Finset V) → Fin q => w ⟨x, mem_singleton_self x⟩)
    fun w : ({x} : Finset V) → Fin q => w ⟨x, mem_singleton_self x⟩
  simp only [Pi.sub_apply] at e
  rw [← e]
  exact norm_submatrix_le (M - 1) hinj hinj

/-- A product over the sites of `B` of matrices within `b` of the identity. -/
theorem norm_productOp_sub_one_le {b : ℝ} (hb : 0 ≤ b) (M : V → Matrix (Fin q) (Fin q) ℂ)
    (B : Finset V) (h : ∀ x ∈ B, ‖M x - 1‖ ≤ b) :
    ‖productOp (fun x => if x ∈ B then M x else 1) - 1‖ ≤ (1 + b) ^ #B - 1 := by
  induction B using Finset.induction_on with
  | empty => simp [productOp_one]
  | insert x B hx ih =>
    have e : productOp (fun y => if y ∈ insert x B then M y else 1) =
        productOp (fun y => if y = x then M x else 1) * productOp fun y => if y ∈ B then M y else 1 := by
      rw [productOp_mul]
      congr 1
      funext y
      rcases eq_or_ne y x with rfl | hy
      · simp [hx]
      · simp [hy]
    set A := productOp (fun y => if y = x then M x else 1) with hA
    set C := productOp fun y => if y ∈ B then M y else 1 with hC
    have h1 : ‖A - 1‖ ≤ b := (norm_productOp_single_sub_one_le x (M x)).trans (h x (mem_insert_self _ _))
    have h2 := ih fun y hy => h y (mem_insert_of_mem hy)
    have e2 : A * C - 1 = (A - 1) * (C - 1) + (A - 1) + (C - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
      abel
    have h3 : 0 ≤ (1 + b) ^ #B - 1 := (norm_nonneg _).trans h2
    rw [e, e2, card_insert_of_notMem hx, pow_succ]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hb)) h1)) h2).trans_eq ?_)
    ring

end LocalStability

/-- The part of `K_z` on a group `B` of sites is within `(1 + 3t)^|B| - 1` of the identity. -/
theorem norm_noiseOn_sub_one_le [NeZero q] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (B : Finset V)
    (z : V → NoiseIndex q) : ‖noiseOn t B z - 1‖ ≤ (1 + 3 * t) ^ #B - 1 :=
  LocalStability.norm_productOp_sub_one_le (by positivity) (fun x => noiseK t (z x)) B
    fun x _ => norm_noiseK_sub_one_le h0 h1 (z x)

/-- The part of `K_z` on a group `B` of sites has an inverse on the same sites that is within
`(1 + 6t)^|B| - 1` of the identity. -/
theorem exists_inv_noiseOn [NeZero q] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 6) (B : Finset V)
    (z : V → NoiseIndex q) : ∃ J : Op V q, SupportedOn B J ∧ noiseOn t B z * J = 1 ∧
      J * noiseOn t B z = 1 ∧ ‖J - 1‖ ≤ (1 + 6 * t) ^ #B - 1 := by
  have hu : ∀ x, IsUnit (noiseK t (z x)).det := fun x =>
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_noiseK h0 h1 (z x)).1
  refine ⟨productOp fun x => if x ∈ B then (noiseK t (z x))⁻¹ else 1,
    LocalStability.supportedOn_productOp fun x hx => if_neg hx, ?_, ?_,
    LocalStability.norm_productOp_sub_one_le (by positivity) (fun x => (noiseK t (z x))⁻¹) B
      fun x _ => (isUnit_noiseK h0 h1 (z x)).2⟩
  · rw [noiseOn, productOp_mul, ← productOp_one]
    congr 1
    funext x
    split_ifs
    exacts [mul_nonsing_inv _ (hu x), Matrix.one_mul 1]
  · rw [noiseOn, productOp_mul, ← productOp_one]
    congr 1
    funext x
    split_ifs
    exacts [nonsing_inv_mul _ (hu x), Matrix.one_mul 1]

theorem noiseOn_union [NeZero q] (t : ℝ) {B B' : Finset V} (h : Disjoint B B')
    (z : V → NoiseIndex q) : noiseOn t (B ∪ B') z = noiseOn t B z * noiseOn t B' z := by
  rw [LocalStability.noiseOn_mul_noiseOn t h]
  congr 1
  funext x
  simp [LocalStability.merge]

/-- Grouping the sites: `K_z` is the product of its parts on disjoint groups that cover all sites. -/
theorem noiseAll_eq_prod [NeZero q] (t : ℝ) (z : V → NoiseIndex q) (L : List (Finset V))
    (hd : L.Pairwise Disjoint) (hL : ∀ x, ∃ B ∈ L, x ∈ B) :
    noiseAll t z = (L.map fun B => noiseOn t B z).prod := by
  have h : ∀ L : List (Finset V), L.Pairwise Disjoint →
      (L.map fun B => noiseOn t B z).prod = noiseOn t {x | ∃ B ∈ L, x ∈ B} z := by
    intro L hd
    induction L with
    | nil => simp [LocalStability.noiseOn_empty]
    | cons B L ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
      have h3 : Disjoint B ({x | ∃ B' ∈ L, x ∈ B'} : Finset V) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨B', hB', hx'⟩ := (mem_filter.mp hx').2
        exact disjoint_left.mp (h1 B' hB') hx hx'
      rw [List.map_cons, List.prod_cons, ih h2, ← noiseOn_union t h3]
      congr 1
      ext x
      simp
  rw [h L hd, ← LocalStability.noiseOn_univ]
  congr 1
  ext x
  simpa using hL x

end Groups

end GibbsDepth
