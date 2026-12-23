/-! ### Dyson coefficients -/

/-- The weights of the monomials on a simplex are submultiplicative. -/
theorem simplexWeight_append_le (m₁ m₂ : List ℕ) :
    simplexWeight (m₁ ++ m₂) ≤ simplexWeight m₁ * simplexWeight m₂ := by
  induction m₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton m₂ a ih =>
    rw [← List.append_assoc, simplexWeight_concat, simplexWeight_concat, List.length_append, List.sum_append]
    have h1 : ((m₁.length + m₂.length + 1 + (m₁.sum + m₂.sum + a) : ℕ) : ℝ)⁻¹ ≤
        ((m₂.length + 1 + (m₂.sum + a) : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < m₂.length + 1 + (m₂.sum + a)))
        (by exact_mod_cast (by omega))
    calc _ ≤ simplexWeight m₁ * simplexWeight m₂ * ((m₂.length + 1 + (m₂.sum + a) : ℕ) : ℝ)⁻¹ :=
          mul_le_mul ih h1 (by positivity) (mul_nonneg (simplexWeight_nonneg _) (simplexWeight_nonneg _))
      _ = _ := by rw [mul_assoc]

/-- The absolute values of the Dyson coefficients are submultiplicative at a letter. -/
theorem abs_coef_append_cons_le {α : Type*} (deg : α → ℕ) (t : ℝ) (w₁ : List α) (a : α) (w₂ : List α) :
    |IntervalDyson.coef deg t (w₁ ++ a :: w₂)| ≤
      |IntervalDyson.coef deg t w₁| * |IntervalDyson.coef deg t [a]| * |IntervalDyson.coef deg t w₂| := by
  simp only [IntervalDyson.coef, abs_mul, abs_pow, abs_of_nonneg (simplexWeight_nonneg _)]
  have h1 := simplexWeight_append_le (w₁.map deg) ((a :: w₂).map deg)
  have h2 := simplexWeight_append_le [deg a] (w₂.map deg)
  have e : (w₁ ++ a :: w₂).length + ((w₁ ++ a :: w₂).map deg).sum =
      (w₁.length + (w₁.map deg).sum) + ([a].length + ([a].map deg).sum) + (w₂.length + (w₂.map deg).sum) := by
    simp only [List.length_append, List.length_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.length_nil, List.map_nil, List.sum_nil]
    ring
  rw [e, pow_add, pow_add, List.map_append]
  have h3 : simplexWeight (w₁.map deg ++ (a :: w₂).map deg) ≤
      simplexWeight (w₁.map deg) * (simplexWeight ([a].map deg) * simplexWeight (w₂.map deg)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (simplexWeight_nonneg _))
  have h4 : 0 ≤ |t| ^ (w₁.length + (w₁.map deg).sum) * |t| ^ ([a].length + ([a].map deg).sum) *
      |t| ^ (w₂.length + (w₂.map deg).sum) := by positivity
  calc _ ≤ |t| ^ (w₁.length + (w₁.map deg).sum) * |t| ^ ([a].length + ([a].map deg).sum) *
        |t| ^ (w₂.length + (w₂.map deg).sum) *
          (simplexWeight (w₁.map deg) * (simplexWeight ([a].map deg) * simplexWeight (w₂.map deg))) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

/-! ### The letters of a bin step -/

namespace Scales

variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b) {ν : ℝ → ℂ}
  (hν : RapidKernel ν) (prm : GateParams)

/-- The new and the old family of a bin step of `Z` agree on all labels near `Z`. -/
theorem binFam_agree {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j) {B : ℕ} {t : Finset (Site L) × ℕ}
    (ht : t.1 = Z) {Y : Finset (Site L)}
    (hY : (torusLabels L r₀).supp Y ⊆ thicken Z (G.len j / (200 * (r₀ + 1)) * r₀)) :
    G.binFam H B j Z true t Y = G.binFam H B j Z false t Y := by
  subst ht
  have h1 : (torusLabels L r₀).supp t.1 ⊆ thicken t.1 (G.len j / (200 * (r₀ + 1)) * r₀) :=
    (torusLabels.supp_subset t.1).trans (subset_thicken t.1 _)
  simp only [binFam, TermLabels.binFamily, if_true, Bool.false_eq_true, if_false]
  by_cases hYZ : Y = t.1
  · subst hYZ
    rw [Function.update_self, Function.update_self, G.oldFamily_eq_newFamily H hZ h1]
  · rw [Function.update_of_ne hYZ, Function.update_of_ne hYZ, G.oldFamily_eq_newFamily H hZ hY]

theorem binFam_eq_of_ne {j : ℕ} {Z : Finset (Site L)} {B : ℕ} {t : Finset (Site L) × ℕ} (ht : t.1 ≠ Z) :
    G.binFam H B j Z true t = G.binFam H B j Z false t := by
  simp only [binFam, if_neg ht]

/-- The new and the old coefficients of the main generator of a bin step agree. -/
theorem binMain_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (t : Finset (Site L) × ℕ) :
    G.binMain H (ν := ν) prm j Z true t = G.binMain H (ν := ν) prm j Z false t := by
  by_cases ht : t.1 = Z
  · rw [binMain, binMain]
    refine (G.terms_binFam H prm.B j Z true t).Dmain_congr (G.terms_binFam H prm.B j Z false t) (H.support t.1)
      prm.c fun Y hY => G.binFam_agree H hZ ht (hY.trans ?_)
    rw [ht]
    exact (torusLabels.iterate_reach_subset (suzuki (numColors r₀) prm.kS) (prm.c.K₀ + 1) Z).trans
      (thicken_mono Subset.rfl hmain)
  · rw [binMain, binMain, G.binFam_eq_of_ne H ht]

/-- **Locality of a letter.** The new and the old letters of a bin step agree if the leg of the letter stays within the
distance where the two families agree. -/
theorem binLetter_eq {j : ℕ} {Z : Finset (Site L)} (hZ : Z ∈ G.late j)
    (hmain : (prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀) ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    (t : Finset (Site L) × ℕ) {x : Leg.GLetter (Finset (Site L))}
    (hx : ∀ y, x = Sum.inl y → (y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
      (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2 ≤ G.len j / (200 * (r₀ + 1)) * r₀) :
    G.binLetter H (ν := ν) prm j Z true t x = G.binLetter H (ν := ν) prm j Z false t x := by
  by_cases ht : t.1 = Z
  · have hF := G.terms_binFam H prm.B j Z true t
    have hF' := G.terms_binFam H prm.B j Z false t
    have hcone : ∀ Y, (torusLabels L r₀).supp Y ⊆
        ((torusLabels L r₀).reach (suzuki (numColors r₀) prm.kS))^[prm.c.K₀ + 1] t.1 →
          G.binFam H prm.B j Z true t Y = G.binFam H prm.B j Z false t Y := fun Y hY =>
      G.binFam_agree H hZ ht (hY.trans (by
        rw [ht]
        exact (torusLabels.iterate_reach_subset (suzuki (numColors r₀) prm.kS) (prm.c.K₀ + 1) Z).trans
          (thicken_mono Subset.rfl hmain)))
    rcases x with y | y
    · have h1 := hx y rfl
      rw [binLetter, binLetter]
      cases hp : (torusLabels L r₀).legBound prm.kS t.1 y.2.1.2.2 with
      | none =>
        rw [hF.glOp_inl_eq_zero (H.support t.1) prm.c hp, hF'.glOp_inl_eq_zero (H.support t.1) prm.c hp]
      | some B =>
        have h2 := (TermLabels.legBound_subset_thicken prm.kS t.1 hp).trans (thicken_mono Subset.rfl h1)
        rw [ht] at h2
        exact hF.glOp_congr_inl hF' (H.support t.1) prm.c hcone hp fun Y hY =>
          G.binFam_agree H hZ ht (hY.trans h2)
    · rw [binLetter, binLetter]
      exact hF.glOp_inr_congr hF' (H.support t.1) prm.c hcone y
  · rw [binLetter, binLetter, G.binFam_eq_of_ne H ht]

omit [NeZero L] in
/-- The leg of a near letter stays within the distance where the two families agree. -/
theorem near_radius_le {j : ℕ} (hzone : 4 * G.side prm.i ≤ G.len j / (200 * (r₀ + 1)) * r₀)
    {x : Leg.GLetter (Finset (Site L))} (hx : ¬ G.IsFar prm x) : ∀ y, x = Sum.inl y →
      (y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
        (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2 ≤ G.len j / (200 * (r₀ + 1)) * r₀ := by
  rintro y rfl
  have h1 := not_lt.mp hx
  have h2 := le_max_right ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
    ((y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
      (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2)
  have h3 : letterRad (r₀ := r₀) prm (Sum.inl y : Leg.GLetter (Finset (Site L))) =
      max ((prm.c.K₀ + 1) * (nStages (r₀ := r₀) prm * r₀))
        ((y.2.1.2.1 + 1) * (nStages (r₀ := r₀) prm * r₀) +
          (2 * nStages (r₀ := r₀) prm + 1) * r₀ * Leg.legRes y.2.1.2.2) := rfl
  rw [h3] at h1
  have h4 := Nat.div_le_self (G.side prm.i) 8
  omega

section Bin
variable {j : ℕ} {Z : Finset (Site L)} {t : Finset (Site L) × ℕ} {new : Bool}

include hν in
/-- The letters of a bin step are absolutely summable at the radius `1 / B`. -/
theorem summable_letters (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    Summable fun x => ‖G.binLetter H (ν := ν) prm j Z new t x‖ * |(1 / prm.B : ℝ)| ^ Leg.glDeg x := by
  have hh := G.terms_binFam H prm.B j Z new t
  have hb := binFam_strength_nonneg H prm.B t
  have h1 := (StepWords.hasSum_letters_at (nw := prm.c.nw) (s := |(1 / prm.B : ℝ)|) norm_one_matrix_le
    (hh.hasSum_rest prm.c hb prm.kS (H.support t.1) (H.hermitian t.1) hν ha |(1 / prm.B : ℝ)|)
    (hh.summable_stepLeg hb prm.kS (H.support t.1) hν ha |(|(1 / prm.B : ℝ)|)|)
    (by rw [abs_abs]; exact hτ.trans_lt (by norm_num))).2
  simpa only [abs_abs] using h1

include hν in
/-- The words of a bin step are absolutely summable with the norms of their letters. -/
theorem summable_wordNorms (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    Summable fun w : List (Leg.GLetter (Finset (Site L))) =>
      |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| *
        (w.map fun x => ‖G.binLetter H (ν := ν) prm j Z new t x‖).prod :=
  (IntervalDyson.tsum_words_le (fun _ => norm_nonneg _) (G.summable_letters H hν prm ha hτ)).1

omit [NeZero L] in
theorem abs_farCoef_le (w : List (Leg.GLetter (Finset (Site L)))) :
    |G.farCoef prm w| ≤ |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := by
  rw [farCoef]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

omit [NeZero L] in
theorem abs_nearInvCoef_le (w : List (Leg.GLetter (Finset (Site L)))) :
    |G.nearInvCoef prm w| ≤ |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := by
  rw [nearInvCoef]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · rw [abs_zero]; exact abs_nonneg _

/-- The propagator of all letters of a bin step. -/
def letterSum (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))), IntervalDyson.coef Leg.glDeg (1 / prm.B) w •
    (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod

/-- The far part of a bin step: the words with a far letter. -/
def farSum (j : ℕ) (Z : Finset (Site L)) (new : Bool) (t : Finset (Site L) × ℕ) : Op (Site L) q :=
  ∑' w : List (Leg.GLetter (Finset (Site L))), G.farCoef prm w •
    (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod

include hν in
/-- **A bin step** is the propagator of its letters times its truncated main propagator. -/
theorem binProp_eq_letterSum (ha : 0 < prm.a) (hτ : ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
    ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2) :
    G.binProp H (ν := ν) prm.B j Z new t = G.letterSum H (ν := ν) prm j Z new t *
      truncProp (G.binMain H (ν := ν) prm j Z new t) prm.c.N (1 / prm.B) := by
  have h1 := (G.terms_binFam H prm.B j Z new t).hasSum_bin prm.c (binFam_strength_nonneg H prm.B t) prm.kS
    (H.support t.1) (H.hermitian t.1) hν ha (τ := 1 / prm.B) hτ
  have h2 := (GateSums.summable_words norm_one_matrix_le (fun _ => le_rfl)
    (G.summable_wordNorms H hν prm ha hτ)).of_norm.hasSum
  exact h1.unique (h2.mul_right _)

include hν in
/-- **Near and far words.** The propagator of the letters is the propagator of the near letters plus the far part, if
the near letters of the bin step are those of the old family. -/
theorem letterSum_eq (ha : 0 < prm.a)
    (hτ : ∀ new : Bool, ∑ i ∈ range (2 * prm.c.N + 1), |(1 / prm.B : ℝ)| ^ i *
      ‖defectPart (G.binMain H (ν := ν) prm j Z new t) prm.c.N i‖ ≤ 1 / 2)
    (hnear : ∀ x, ¬ G.IsFar prm x →
      G.binLetter H (ν := ν) prm j Z new t x = G.binLetter H (ν := ν) prm j Z false t x) :
    G.letterSum H (ν := ν) prm j Z new t = G.nearProp H (ν := ν) prm j Z t + G.farSum H (ν := ν) prm j Z new t := by
  have hc : ∀ w : List (Leg.GLetter (Finset (Site L))),
      |if ∀ x ∈ w, ¬ G.IsFar prm x then IntervalDyson.coef Leg.glDeg (1 / prm.B) w else 0| ≤
        |IntervalDyson.coef Leg.glDeg (1 / prm.B) w| := fun w => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h1 := (GateSums.summable_words norm_one_matrix_le hc (G.summable_wordNorms H hν prm ha (hτ false))).of_norm
  have h2 := (GateSums.summable_words norm_one_matrix_le (G.abs_farCoef_le prm)
    (G.summable_wordNorms H hν prm ha (hτ new))).of_norm
  have h3 := h1.hasSum.add h2.hasSum
  have h4 : HasSum (fun w : List (Leg.GLetter (Finset (Site L))) =>
      IntervalDyson.coef Leg.glDeg (1 / prm.B) w • (w.map (G.binLetter H (ν := ν) prm j Z new t)).prod) _ :=
    h3.congr_fun fun w => ?_
  · exact h4.tsum_eq
  · by_cases hw : ∀ x ∈ w, ¬ G.IsFar prm x
    · have e : ¬ ∃ x ∈ w, G.IsFar prm x := by push_neg; exact hw
      rw [if_pos hw, farCoef, if_neg e, zero_smul, add_zero]
      congr 2
      exact List.map_congr_left fun x hx => hnear x (hw x hx)
    · have e : ∃ x ∈ w, G.IsFar prm x := by push_neg at hw; exact hw
      rw [if_neg hw, farCoef, if_pos e, zero_smul, zero_add]

end Bin

end Scales
