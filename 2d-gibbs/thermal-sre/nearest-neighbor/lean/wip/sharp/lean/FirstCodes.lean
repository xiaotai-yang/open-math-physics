import GibbsDepth.CircuitVisits
import GibbsDepth.StorageSites

/-!
# The first codes: the product input as an exact average of codes

The product input of a change of scale is maximally mixed at the storage sites and has noisy letters
elsewhere. It is an exact average of the mixtures of the vectors of a labelled code, over the shifts of the
labels and over the members of the ensemble of the code (phases and shifts of the letters). So the first visit
can start from any member, and no conversion is needed.

* `labelVecs_eq_cols`: the vectors of a labelled code as columns in the sense of `Code.cols`.
* `gradedData_labelFrame`, `isFrame_labelFrame`: the frames of the labelled densities `c + σ H_z`.
* `average_labels`: for a fixed seed and uniform shifts, the labels are independent with the law `labelLaw`.
* `first_codes`: the exact average on one tile.
* `exists_first_codes`: the exact average for all tiles, starting from the noisy input `noisyDens`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace FirstCodes
open CircuitVisits ExactCodes GradedGram LetterFrames ProductLaws QuantumCode HidingCode

/-! ### Labelled codes -/

section Labelled
variable {q : ℕ} [NeZero q] {I D S Y : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    [DecidableEq D] [Fintype S]
  [Fintype Y] {m : ℕ} {U : Finset I} {good : Finset I → Prop}

/-- The label matrices, extended by zero to the digits after the seed. -/
def seedMat (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (x : I) : Matrix (Fin (m + 2)) (S ⊕ Y) (ZMod q) :=
  of fun i j => Sum.elim (Mg x i) (fun _ => 0) j

theorem shortLabel_seedMat (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q)
    (y : Word (S ⊕ Y) q) (s : I → Fin (m + 2) → ZMod q) (x : I) :
    shortLabel (seedMat Mg) a (digits y) s x = shortLabel Mg a (seedOf y) s x := by
  rw [shortLabel, shortLabel]
  congr 2
  funext i
  simp [seedMat, mulVec, dotProduct, seedOf]

/-- The vectors of a labelled code are columns of the code. -/
theorem labelVecs_eq_cols (c : Code q I D (S ⊕ Y) 5 U good) (p : Word D q) (r : I × Fin 6 → ZMod q)
    (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (s : I → Fin (m + 2) → ZMod q)
    (F : I → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ) :
    labelVecs c p r Mg a s F = fun y k => c.cols p r (seedMat Mg) a s F k y := by
  funext y k
  rw [labelVecs, Code.cols, of_apply]
  simp only [shortLabel_seedMat]

/-- The parameters of the frames of the labelled densities. The center `c x` is close to the noisy letter, and
the spread `σ` is small compared with the noise. -/
theorem gradedData_labelFrame {w : I → Fin q} {δ : I → ℝ} {c : I → Matrix (Fin q) (Fin q) ℂ} {σ τ : ℝ}
    (hσ : 0 ≤ σ) (hc : ∀ x ∉ U, (c x).IsHermitian ∧ trace (c x) = 1)
    (hδ : ∀ x ∉ U, 0 < δ x ∧ 2 * (q : ℝ) ^ 3 * (τ ^ 2 * δ x) ≤ 1 ∧
      8 * (q : ℝ) ^ 2 * (‖c x - noisyLetter (δ x) (w x)‖ + σ) ≤ δ x) :
    GradedData U w (fun x => √(δ x)) (relDev w δ c σ) 0 τ where
  eta x hx := by
    rw [mul_pow, Real.sq_sqrt (hδ x hx).1.le]
    exact (hδ x hx).2.1
  mat x hx z := by
    obtain ⟨h0, -, h2⟩ := hδ x hx
    have h3 : relDev w δ c σ x z - R0 (w x) =
        ((δ x : ℂ))⁻¹ • (c x - noisyLetter (δ x) (w x) + (σ : ℂ) • simplex z) := by
      have h4 : (δ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
      have h5 : R0 (w x) = ((δ x : ℂ))⁻¹ • ((δ x : ℂ) • R0 (w x)) := by
        rw [smul_smul, inv_mul_cancel₀ h4, one_smul]
      rw [relDev, h5, ← smul_sub, R0, noisyLetter]
      congr 1
      push_cast
      module
    have h4 : ‖relDev w δ c σ x z - R0 (w x)‖ ≤ (δ x)⁻¹ * (‖c x - noisyLetter (δ x) (w x)‖ + σ) := by
      rw [h3, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right ?_ _))
        (inv_nonneg.mpr h0.le)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
      exact mul_le_of_le_one_right hσ (norm_simplex_le z)
    calc 8 * (q : ℝ) ^ 2 * (‖relDev w δ c σ x z - R0 (w x)‖ + τ * ‖(0 : I → Fin q × Fin q →
        Matrix (Fin q) (Fin q) ℂ) x z‖) =
          8 * (q : ℝ) ^ 2 * ‖relDev w δ c σ x z - R0 (w x)‖ := by
            rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero, add_zero]
      _ ≤ 8 * (q : ℝ) ^ 2 * ((δ x)⁻¹ * (‖c x - noisyLetter (δ x) (w x)‖ + σ)) := by gcongr
      _ = (δ x)⁻¹ * (8 * (q : ℝ) ^ 2 * (‖c x - noisyLetter (δ x) (w x)‖ + σ)) := by ring
      _ ≤ (δ x)⁻¹ * δ x := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h0.le)
      _ = 1 := inv_mul_cancel₀ h0.ne'
  herm₀ x hx z := by
    rw [relDev, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
      (hc x hx).1.eq, (simplex_isHermitian z).eq, conjTranspose_single, star_one, star_inv₀, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal]
  herm₁ x _ z := by rw [Pi.zero_apply, Pi.zero_apply]; exact isHermitian_zero
  trace₀ x hx z := by
    rw [relDev, trace_smul, trace_add, trace_sub, trace_smul, trace_simplex, (hc x hx).2,
      trace_single_eq_same,
      sub_self, smul_zero, add_zero, smul_zero]
  trace₁ x _ z := by rw [Pi.zero_apply, Pi.zero_apply, trace_zero]

/-- The one-site vectors of the labelled densities `c + σ H_z` are frames. -/
theorem isFrame_labelFrame (hq : 2 ≤ q) {w : I → Fin q} {δ : I → ℝ} {c : I → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hc : ∀ x ∉ U, (c x).IsHermitian ∧ trace (c x) = 1)
    (hδ : ∀ x ∉ U, 0 < δ x ∧ 2 * (q : ℝ) ^ 3 * δ x ≤ 1 ∧
      8 * (q : ℝ) ^ 2 * (‖c x - noisyLetter (δ x) (w x)‖ + σ) ≤ δ x) (x : I) (z : Fin q × Fin q) :
    IsFrame (labelFrame U w δ c σ x z) (if x ∈ U then (q : ℂ)⁻¹ • 1 else c x + (σ : ℂ) • simplex z) := by
  have h1 := gradedData_labelFrame (U := U) (τ := 1) hσ hc fun x hx => by simpa using hδ x hx
  have h2 := h1.isFrame hq (s := 1) (by simp) x z
  rw [Complex.ofReal_one] at h2
  have h3 : gradedDens U w (fun x => √(δ x)) (relDev w δ c σ) 0 1 x z =
      if x ∈ U then (q : ℂ)⁻¹ • 1 else c x + (σ : ℂ) • simplex z := by
    rw [gradedDens]
    split_ifs with hx
    · rfl
    · have h0 := (hδ x hx).1
      have h3 : ((√(δ x) : ℝ) : ℂ) ^ 2 = δ x := by rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le]
      rw [one_mul, h3, one_smul, Pi.zero_apply, Pi.zero_apply, add_zero, relDev, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne'), one_smul]
      abel
  rw [← h3]
  exact h2

end Labelled

/-! ### The average over the shifts of the labels -/

section Average
variable {q : ℕ} [NeZero q] {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] {m : ℕ}

/-- The sum over the shifts at one site. -/
theorem sum_shift (a : Fin q × Fin q) (l : Fin (m + 2) → ZMod q) (f : Fin q × Fin q →
    Matrix (Fin q) (Fin q) ℂ) :
    ∑ u : Fin (m + 2) → ZMod q, f (pickLabel a (l + u)) =
      ((q : ℂ) ^ (m + 2)) • ∑ z, (labelLaw q m a z : ℂ) • f z := by
  refine (Equiv.sum_comp (Equiv.addLeft l) fun u => f (pickLabel a u)).trans ?_
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := fun u => pickLabel a u) (fun _ _ => mem_univ _), smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_congr rfl fun u hu => by
      rw [(mem_filter.mp hu).2], sum_const, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  exact_mod_cast ClassicalLabels.card_pickLabel (m := m) a z

/-- **Uniform shifts.** For a fixed seed `l` and uniform shifts, the labels are independent with the law
`labelLaw`. -/
theorem average_labels (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (a : I → Fin q × Fin q) (l : S → ZMod q)
    (f : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ) :
    ∑ s : I → Fin (m + 2) → ZMod q, productOp (fun x => f x (shortLabel Mg a l s x)) =
      ((q : ℂ) ^ (m + 2)) ^ Fintype.card I • productOp fun x => ∑ z, (labelLaw q m (a x) z : ℂ) • f x z := by
  refine (LocalStability.sum_productOp fun x (u : Fin (m + 2) → ZMod q) =>
    f x (pickLabel (a x) (Mg x *ᵥ l + u))).trans ?_
  simp only [sum_shift]
  rw [LocalStability.productOp_smul, prod_const, card_univ]

end Average

/-! ### The first codes on one tile -/

section First
variable {q : ℕ} [NeZero q] {I D S Y : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    [DecidableEq D] [Fintype S]
  [DecidableEq S] [Fintype Y] [DecidableEq Y] {m : ℕ} {U : Finset I} {good : Finset I → Prop}

/-- The number of members of the ensemble, with the shifts of the labels. -/
def memberCount (q m v d : ℕ) : ℕ := q ^ ((m + 2) * v + (d + v * 6))

/-- **The first codes.** The product density with maximally mixed storage sites and noisy letters elsewhere is
the exact average of the mixtures of the vectors of a labelled code with the centers `firstCenter`, over the
shifts `s` of the labels and the members `(p, r)` of the ensemble. -/
theorem first_codes (hq : 2 ≤ q) (c : Code q I D (S ⊕ Y) 5 U good) (Mg : I → Matrix (Fin (m + 2)) S (ZMod q))
    (a : I → Fin q × Fin q) (w : I → Fin q) {δ : I → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hδ : ∀ x ∉ U, 0 < δ x ∧ 2 * (q : ℝ) ^ 3 * δ x ≤ 1 ∧ 16 * (q : ℝ) ^ 2 * σ ≤ δ x) :
    productOp (fun x => if x ∈ U then (q : ℂ)⁻¹ • 1 else noisyLetter (δ x) (w x)) =
      ((memberCount q m (Fintype.card I) (Fintype.card D) : ℕ) : ℂ)⁻¹ • ∑ s : I → Fin (m + 2) → ZMod q,
        ∑ p : Word D q, ∑ r : I × Fin 6 → ZMod q,
          codeDensity (labelVecs c p r Mg a s (labelFrame U w δ (firstCenter m w δ σ a) σ)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  set c₉ := firstCenter m w δ σ a with hc₉
  have hlaw : ∀ x, ∑ z, (labelLaw q m (a x) z : ℂ) = 1 :=
      fun x => by exact_mod_cast sum_labelLaw (m := m) (a x)
  -- the mean of the simplex
  let H : I → Matrix (Fin q) (Fin q) ℂ := fun x => ∑ z, (labelLaw q m (a x) z : ℂ) • simplex z
  have hH1 : ∀ x, ‖H x‖ ≤ 1 := fun x => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => ?_).trans (sum_labelLaw (m := m) (a x)).le)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
    exact mul_le_of_le_one_right (labelLaw_pos _ _).le (norm_simplex_le z)
  have hHh : ∀ x, (H x).IsHermitian := fun x => by
    rw [IsHermitian, conjTranspose_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [conjTranspose_smul, (simplex_isHermitian z).eq, Complex.star_def, Complex.conj_ofReal]
  have hHt : ∀ x, trace (H x) = 0 := fun x => by
    rw [trace_sum]
    exact sum_eq_zero fun z _ => by rw [trace_smul, trace_simplex, smul_zero]
  have hnh : ∀ x, (noisyLetter (δ x) (w x)).IsHermitian := fun x => by
    rw [noisyLetter, IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one,
      conjTranspose_single, star_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hnt : ∀ x, trace (noisyLetter (δ x) (w x)) = 1 := fun x => by
    rw [noisyLetter, trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one,
      Fintype.card_fin, smul_eq_mul,
      smul_eq_mul]
    push_cast
    field_simp
    ring
  have hF := isFrame_labelFrame (U := U) hq (w := w) (δ := δ) (c := c₉) hσ (fun x _ => ⟨by
      rw [hc₉, firstCenter]
      refine (hnh x).sub ?_
      rw [IsHermitian, conjTranspose_smul, (hHh x).eq, Complex.star_def, Complex.conj_ofReal], by
      rw [hc₉, firstCenter, trace_sub, hnt, trace_smul, hHt x, smul_zero, sub_zero]⟩) fun x hx =>
    ⟨(hδ x hx).1, (hδ x hx).2.1, by
      refine le_trans ?_ (hδ x hx).2.2
      have h1 : ‖c₉ x - noisyLetter (δ x) (w x)‖ ≤ σ := by
        rw [hc₉, firstCenter, sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hσ]
        exact mul_le_of_le_one_right hσ (hH1 x)
      calc 8 * (q : ℝ) ^ 2 * (‖c₉ x - noisyLetter (δ x) (w x)‖ + σ) ≤ 8 * (q : ℝ) ^ 2 * (σ + σ) := by gcongr
        _ = 16 * (q : ℝ) ^ 2 * σ := by ring⟩
  set F := labelFrame U w δ c₉ σ with hFdef
  let ξ : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ := fun x z =>
    if x ∈ U then (q : ℂ)⁻¹ • 1 else c₉ x + (σ : ℂ) • simplex z
  -- the average over the members, for fixed shifts of the labels
  have h1 : ∀ s : I → Fin (m + 2) → ZMod q, ∑ p : Word D q, ∑ r : I × Fin 6 → ZMod q,
      codeDensity (labelVecs c p r Mg a s F) = (Fintype.card (Word (S ⊕ Y) q) : ℂ)⁻¹ • ∑ y : Word (S ⊕ Y) q,
        ((q ^ (Fintype.card D + Fintype.card I * 6) : ℕ) : ℂ) •
          productOp fun x => ξ x (shortLabel Mg a (seedOf y) s x) := fun s => by
    simp only [codeDensity, ← smul_sum]
    congr 1
    rw [smul_sum]
    refine (sum_congr rfl fun p _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun y _ => ?_))
    exact c.average (ξ := fun y x => ξ x (shortLabel Mg a (seedOf y) s x))
      (f := fun y x => F x (shortLabel Mg a (seedOf y) s x)) (fun y x => hF x _) y
  -- the average over the shifts of the labels
  have h2 : ∀ l : S → ZMod q, ∑ s : I → Fin (m + 2) → ZMod q, productOp (fun x => ξ x (shortLabel Mg a l s x))
      =
      ((q : ℂ) ^ (m + 2)) ^ Fintype.card I •
        productOp fun x => if x ∈ U then (q : ℂ)⁻¹ • 1 else noisyLetter (δ x) (w x) := fun l => by
    rw [average_labels]
    congr 2
    funext x
    by_cases hx : x ∈ U
    · simp only [ξ, hx, if_true]
      rw [← sum_smul, hlaw, one_smul]
    · simp only [ξ, hx, if_false, smul_add, sum_add_distrib]
      rw [← sum_smul, hlaw, one_smul, hc₉, firstCenter, smul_sum]
      have h3 : ∑ z, (labelLaw q m (a x) z : ℂ) • (σ : ℂ) • simplex z =
          ∑ z, (σ : ℂ) • (labelLaw q m (a x) z : ℂ) • simplex z := sum_congr rfl fun z _ => smul_comm _ _ _
      rw [h3, sub_add_cancel]
  have hN : ((memberCount q m (Fintype.card I) (Fintype.card D) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q))
  have hM : (Fintype.card (Word (S ⊕ Y) q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h5 : ((memberCount q m (Fintype.card I) (Fintype.card D) : ℕ) : ℂ) =
      ((q ^ (Fintype.card D + Fintype.card I * 6) : ℕ) : ℂ) * ((q : ℂ) ^ (m + 2)) ^ Fintype.card I := by
    rw [memberCount]; push_cast; rw [pow_add, pow_mul, mul_comm]
  -- all messages have the same average
  have h6 : ∑ s : I → Fin (m + 2) → ZMod q, ∑ p : Word D q, ∑ r : I × Fin 6 → ZMod q,
      codeDensity (labelVecs c p r Mg a s F) = ((memberCount q m (Fintype.card I) (Fintype.card D) : ℕ) : ℂ) •
        productOp fun x => if x ∈ U then (q : ℂ)⁻¹ • 1 else noisyLetter (δ x) (w x) := by
    rw [sum_congr rfl fun s _ => h1 s, ← smul_sum, sum_comm, sum_congr rfl fun y _ => by
      rw [← smul_sum, h2, smul_smul,
      ← h5], sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hM, one_smul]
  rw [h6, smul_smul, inv_mul_cancel₀ hN, one_smul]

end First

/-! ### The first codes on all tiles -/

/-- **The first codes of a change of scale.** The noisy input with maximally mixed spins on `R` is an exact
positive combination of tensor products over the tiles of the mixtures of the vectors of the codes `C b`. The
storage sites `U` are maximally mixed spins of the input. All other sites have noisy letters `w' e`, and the
codes have the labelled densities with the centers `firstCenter` and the spread `σ`. -/
theorem exists_first_codes {q : ℕ} [NeZero q] (hq : 2 ≤ q) {Λ 𝓑 D S Y : Type} [Fintype Λ]
    [DecidableEq Λ] [Fintype 𝓑]
    [DecidableEq 𝓑] [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] [Fintype Y]
      [DecidableEq Y] (π : Λ → 𝓑)
    {m : ℕ} {R U : Finset Λ} (hU : U ⊆ R) {good : ∀ b, Finset {x // π x = b} → Prop}
    (C : ∀ b, Code q {x // π x = b} D (S ⊕ Y) 5 (U.subtype fun x => π x = b) (good b))
    (Mg : ∀ b, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q)) (a : Λ → Fin q × Fin q) (w : Word Λ q)
      {δ σ : ℝ}
    (hδ : 0 < δ) (hδ1 : 2 * (q : ℝ) ^ 3 * δ ≤ 1) (hσ : 0 ≤ σ) (hσδ : 16 * (q : ℝ) ^ 2 * σ ≤ δ) :
    ∃ (E : Type) (_ : Fintype E) (P : E → ℝ) (w' : E → Word Λ q) (s : E → ∀ b, {x // π x = b} →
      Fin (m + 2) → ZMod q)
      (p : E → 𝓑 → Word D q) (r : E → ∀ b, {x // π x = b} × Fin 6 → ZMod q), (∀ e, 0 ≤ P e) ∧
      productOp (noisyDens δ w R) = ∑ e, (P e : ℂ) • fiberOp π fun b =>
        codeDensity (labelVecs (C b) (p e b) (r e b) (Mg b) (fun x => a x) (s e b)
          (labelFrame (U.subtype fun x => π x = b) (fun x => w' e x) (fun _ => δ)
            (firstCenter m (fun x => w' e x) (fun _ => δ) σ fun x => a x) σ)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hδ2 : δ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * (q : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ 2 * (q : ℝ) ^ 3 * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      _ ≤ 1 := hδ1
  obtain ⟨P, hP, -, hres⟩ := StorageSites.resolve_noise hδ.le hδ2 w hU univ
  let E₀ : 𝓑 → Type := fun b => ({x // π x = b} → Fin (m + 2) → ZMod q) × Word D q ×
      ({x // π x = b} × Fin 6 → ZMod q)
  let c : 𝓑 → ℝ := fun b => ((memberCount q m (Fintype.card {x // π x = b}) (Fintype.card D) : ℕ) : ℝ)⁻¹
  refine ⟨Word Λ q × ∀ b, E₀ b, inferInstance, fun e => P e.1 * ∏ b, c b, fun e => e.1, fun e b => (e.2 b).1,
    fun e b => (e.2 b).2.1, fun e b => (e.2 b).2.2, fun e => mul_nonneg (hP e.1)
      (prod_nonneg fun b _ => by positivity), ?_⟩
  rw [hres, Fintype.sum_prod_type]
  refine sum_congr rfl fun w' _ => ?_
  -- one resolution of the noise
  have h1 : productOp (StorageSites.siteDens δ w' U univ) = fiberOp π fun b => ∑ e : E₀ b, (c b : ℂ) •
      codeDensity (labelVecs (C b) e.2.1 e.2.2 (Mg b) (fun x => a x) e.1
        (labelFrame (U.subtype fun x => π x = b) (fun x => w' x) (fun _ => δ)
          (firstCenter m (fun x => w' x) (fun _ => δ) σ fun x => a x) σ)) := by
    rw [productOp_eq_fiberOp π]
    congr 1
    funext b
    have h2 := first_codes hq (C b) (Mg b) (fun x => a x) (fun x => w' x) (δ := fun _ => δ) hσ fun x _ =>
      ⟨hδ, hδ1, hσδ⟩
    have h3 : (fun x : {x // π x = b} => StorageSites.siteDens δ w' U univ x) =
        fun x => if x ∈ U.subtype (fun x => π x = b) then (q : ℂ)⁻¹ • 1 else noisyLetter δ (w' x) :=
          funext fun x => by
      rw [StorageSites.siteDens, if_pos (mem_univ _)]
      exact if_congr mem_subtype.symm rfl rfl
    rw [h3, h2, Fintype.sum_prod_type, smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type, smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [c]
    push_cast
    rfl
  have h4 : ∀ ρ : ∀ b, E₀ b → Op {x // π x = b} q, fiberOp π (fun b => ∑ e, (c b : ℂ) • ρ b e) =
      ∑ e : ∀ b, E₀ b, (∏ b, (c b : ℂ)) • fiberOp π fun b => ρ b (e b) := fun ρ => by
    refine (glueOp_sum (Equiv.sigmaFiberEquiv π) fun b e => (c b : ℂ) • ρ b e).trans ?_
    exact sum_congr rfl fun e _ => glueOp_smul (Equiv.sigmaFiberEquiv π) (fun b => (c b : ℂ)) fun b =>
      ρ b (e b)
  rw [h1, h4, smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_smul]
  push_cast
  rfl

end FirstCodes
end GibbsDepth
