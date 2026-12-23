import GibbsDepth.ThermalBlocks
import LocalExpectations.FrameWords

/-!
# One restoration step as a word sum times a local step

A step of the thermal list restores a term `h` of the Hamiltonian. It is the propagator of the generators `θ
↦ -i ∫ ν(u) ∫₀^u e^{it(K + θ h)} h e^{-it(K + θ h)} dt du`. The kernel `ν` decays so fast that only short
real times matter, and there the evolution is described by the block frame.

* `pathFam`: the terms of `K + θ h` as a family of local terms, for a Hamiltonian that depends on the input
  bits.
* `baseGen`: the base generator. In the average over the real times every evolution is replaced by the frame
  map. It is strictly local, and it depends only on the terms near `h`. The base step is its propagator.
* `sumGen_words`: the generator minus the base generator is a small word sum.
* `exists_step_words`: **the result.** The step is `1 + W` times the base step, with a small word sum `W`,
  and the same holds for the inverse. The proof uses the interaction picture with respect to the base step,
  `interGen`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

section Path

open BlockFrame
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)

/-! ### The path of Hamiltonians of one step -/

namespace InputHam

theorem term_supp (x : 𝒳.Cfg) (Z : Finset (Site L)) : SupportedOn (termSupp r₀ Z) ((H.H x).term Z) := by
  by_cases h : DiamLE Z r₀
  · rw [termSupp_eq h]; exact (H.H x).support Z
  · have h0 : (H.H x).term Z = 0 := by_contra fun h' => h ((H.H x).range Z h')
    rw [h0]; exact supportedOn_zero _

theorem term_loc (Z : Finset (Site L)) (x x' : 𝒳.Cfg) (hx : 𝒳.AgreeOn (termSupp r₀ Z) x x') :
    (H.H x).term Z = (H.H x').term Z := by
  by_cases h : DiamLE Z r₀
  · rw [termSupp_eq h] at hx; exact H.loc Z x x' hx
  · have h0 : ∀ x, (H.H x).term Z = 0 := fun x => by_contra fun h' => h ((H.H x).range Z h')
    rw [h0, h0]

theorem norm_term_le (x : 𝒳.Cfg) (Z : Finset (Site L)) : ‖(H.H x).term Z‖ ≤ b := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · rw [H.empty x, norm_zero]; exact Restoration.strength_nonneg (H.H x)
  · exact Restoration.norm_term_le (H.H x) hZ

theorem digitNorm_term_le (Z : Finset (Site L)) (u : 𝒳.I → Bool) :
    digitNorm 𝒳.R (fun y => (H.H (u, y)).term Z) ≤ b + ε := by
  have h1 := digitNorm_add_le 𝒳.one_le_R (fun _ => (H.H (u, fun _ => false)).term Z)
    fun y => (H.H (u, y)).term Z - (H.H (u, fun _ => false)).term Z
  simp only [add_sub_cancel] at h1
  refine h1.trans (add_le_add ?_ (H.low Z u))
  rw [digitNorm_const]
  exact H.norm_term_le _ Z

theorem ε_nonneg (H : InputHam 𝒳 q r₀ b ε) : 0 ≤ ε :=
    (digitNorm_nonneg 𝒳.one_le_R).trans (H.low ∅ fun _ => false)

theorem b_nonneg (H : InputHam 𝒳 q r₀ b ε) : 0 ≤ b :=
    (norm_nonneg _).trans (H.norm_term_le (fun _ => false, fun _ => false) ∅)

theorem term_localFam (Z : Finset (Site L)) :
    LocalFam 𝒳 (termSupp r₀ Z) (b + ε) fun x => (H.H x).term Z where
  supp x := H.term_supp x Z
  loc := H.term_loc Z
  digits := H.digitNorm_term_le Z

end InputHam

/-- The terms on the path `K + θ h`, where `K` is the sum of the terms in `𝒯` and `h` is the term `Z`. -/
def pathTerm (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L)) (θ : ℝ) (x : 𝒳.Cfg) (Y : Finset (Site L)) :
    Op (Site L) q :=
  if Y ∈ 𝒯 then (H.H x).term Y else if Y = Z then (θ : ℂ) • (H.H x).term Z else 0

variable (𝒯 : Finset (Finset (Site L))) (Z : Finset (Site L))

theorem pathTerm_isHermitian (θ : ℝ) (x : 𝒳.Cfg) (Y : Finset (Site L)) : (pathTerm H 𝒯 Z θ x Y).IsHermitian :=
    by
  unfold pathTerm
  split_ifs
  · exact (H.H x).hermitian Y
  · have h := (H.H x).hermitian Z
    rw [IsHermitian, conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  · exact isHermitian_zero

theorem pathTerm_supp (θ : ℝ) (x : 𝒳.Cfg) (Y : Finset (Site L)) :
    SupportedOn (termSupp r₀ Y) (pathTerm H 𝒯 Z θ x Y) := by
  unfold pathTerm
  split_ifs with h1 h2
  · exact H.term_supp x Y
  · subst h2; exact (H.term_supp x Y).smul _
  · exact supportedOn_zero _

/-- The terms on the path as a family of local terms. -/
def pathFam {θ : ℝ} (hθ : |θ| ≤ 1) : TermFam 𝒳 q r₀ (b + ε) ε where
  h := pathTerm H 𝒯 Z θ
  terms := insert Z 𝒯
  herm := pathTerm_isHermitian H 𝒯 Z θ
  supp := pathTerm_supp H 𝒯 Z θ
  zero x Y hY := by
    rw [mem_insert, not_or] at hY
    rw [pathTerm, if_neg hY.2, if_neg hY.1]
  loc Y x x' hx := by
    unfold pathTerm
    split_ifs with h1 h2
    · exact H.term_loc Y x x' hx
    · subst h2; rw [H.term_loc Y x x' hx]
    · rfl
  digits Y u := by
    have hb := H.b_nonneg
    have hε := H.ε_nonneg
    unfold pathTerm
    split_ifs with h1 h2
    · exact H.digitNorm_term_le Y u
    · rw [digitNorm_smul (R := 𝒳.R) (θ : ℂ) fun y => (H.H (u, y)).term Z, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (digitNorm_nonneg 𝒳.one_le_R) hθ).trans (H.digitNorm_term_le Z u)
    · rw [digitNorm_const, norm_zero]; positivity
  low Y u := by
    have hε := H.ε_nonneg
    unfold pathTerm
    split_ifs with h1 h2
    · exact H.low Y u
    · simp only [← smul_sub]
      rw [digitNorm_smul (R := 𝒳.R) (θ : ℂ) fun y => (H.H (u, y)).term Z - (H.H (u, fun _ => false)).term Z,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (digitNorm_nonneg 𝒳.one_le_R) hθ).trans (H.low Z u)
    · simp only [sub_self]; rw [digitNorm_const, norm_zero]; exact hε

variable {𝒯 Z}

theorem ham_pathTerm (hZ : Z ∉ 𝒯) (θ : ℝ) (x : 𝒳.Cfg) (𝒮 : Finset (Finset (Site L))) :
    GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) 𝒮 = ∑ Y ∈ 𝒮 ∩ 𝒯, (H.H x).term Y +
      (θ : ℂ) • (if Z ∈ 𝒮 then (H.H x).term Z else 0) := by
  classical
  have e1 : ∀ Y, pathTerm H 𝒯 Z θ x Y = (if Y ∈ 𝒯 then (H.H x).term Y else 0) +
      if Y = Z then (θ : ℂ) • (H.H x).term Z else 0 := fun Y => by
    unfold pathTerm
    by_cases h1 : Y ∈ 𝒯
    · rw [if_pos h1, if_pos h1, if_neg fun h => hZ (by rwa [← h]), add_zero]
    · rw [if_neg h1, if_neg h1, zero_add]
  rw [GibbsDepth.Words.ham, sum_congr rfl fun Y _ => e1 Y, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    sum_ite_eq']
  split_ifs <;> simp

theorem ham_pathTerm_univ (hZ : Z ∉ 𝒯) (θ : ℝ) (x : 𝒳.Cfg) :
    GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) univ = ∑ Y ∈ 𝒯, (H.H x).term Y + (θ : ℂ) • (H.H x).term Z := by
  rw [ham_pathTerm H hZ, univ_inter, if_pos (mem_univ Z)]

/-! ### Entire extensions in the parameter of the path -/

section Entire
variable {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {M : ℝ}

/-- A bound for the Hamiltonians on the path, also for complex parameters. -/
def pathSize (𝒯 : Finset (Finset (Site L))) (b : ℝ) : ℝ := (#𝒯 + 2) * b

theorem entire_ham (hZ : Z ∉ 𝒯) (x : 𝒳.Cfg) (𝒮 : Finset (Finset (Site L))) :
    Entire (pathSize 𝒯 b) fun θ => GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) 𝒮 := by
  have hb := H.b_nonneg
  have h1 : ‖∑ Y ∈ 𝒮 ∩ 𝒯, (H.H x).term Y‖ ≤ #𝒯 * b := by
    refine (norm_sum_le_of_le _ fun Y _ => H.norm_term_le x Y).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) hb
  have h2 : ‖if Z ∈ 𝒮 then (H.H x).term Z else 0‖ ≤ b := by
    split_ifs
    · exact H.norm_term_le x Z
    · rw [norm_zero]; exact hb
  refine
    ((((Entire.const _).mono h1).add ((Entire.const _).mono h2).time_smul).mono (le_of_eq ?_)).congr fun θ =>
    ham_pathTerm H hZ θ x 𝒮
  rw [pathSize]; ring

theorem entire_evo_path (hZ : Z ∉ 𝒯) (x : 𝒳.Cfg) (𝒮 : Finset (Finset (Site L))) {A : ℝ → Op (Site L) q}
    (hA : Entire M A) (t : ℝ) : Entire (Real.exp (2 * |t| * pathSize 𝒯 b) * M) fun θ =>
      evo (GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) 𝒮) t (A θ) := by
  have h1 := (entire_ham H hZ x 𝒮).smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  refine (Entire.evo (τ := fun _ => t) h1 hA).mono (le_of_eq ?_)
  rw [mul_assoc]

theorem entire_push_path (hZ : Z ∉ 𝒯) (x : 𝒳.Cfg) (t : ℝ) (c : ℕ) : ∀ {M : ℝ} {A : ℝ → Op (Site L) q},
    Entire M A →
    Entire (Real.exp (4 * |t| * pathSize 𝒯 b) ^ c * M) fun θ =>
      (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) c t (A θ) := by
  induction c with
  | zero => intro M A hA; simpa [push] using hA
  | succ c ih =>
    intro M A hA
    have h1 := entire_evo_path H hZ x ((torus L n r₀ w hn hw).joint c) hA t
    have h2 := entire_evo_path H hZ x ((torus L n r₀ w hn hw).shared c) h1 (-t)
    refine ((ih h2).mono (le_of_eq ?_)).congr fun θ => ?_
    · have e : Real.exp (2 * |t| * pathSize 𝒯 b) * Real.exp (2 * |t| * pathSize 𝒯 b) =
          Real.exp (4 * |t| * pathSize 𝒯 b) := by rw [← Real.exp_add]; congr 1; ring
      rw [abs_neg, pow_succ, ← e]; ring
    · rw [push_succ, outer_eq]; rfl

end Entire

/-! ### The base generator -/

section Base
variable {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} (τ : Fin m → ℝ) (c : Fin m → ℂ)

variable (𝒯 Z) in
/-- **The base generator** of a step: in the average over the real times every evolution is replaced by the
frame map. It is strictly local. -/
def baseGen (θ : ℝ) (x : 𝒳.Cfg) : Op (Site L) q :=
  ∑ a, c a • (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z)

variable {τ c} {T η G : ℝ}

theorem baseGen_supp (θ : ℝ) (x : 𝒳.Cfg) :
    SupportedOn (thicken (termSupp r₀ Z) (48 * (L / n))) (baseGen H 𝒯 Z hn hw τ c θ x) :=
  SupportedOn.sum fun a _ => (((torus L n r₀ w hn hw).supportedOn_push (pathTerm_supp H 𝒯 Z θ x) 16 (τ a)
    (H.term_supp x Z)).mono ((torus_coreach_subset 16 _).trans
      (thicken_mono Subset.rfl (le_of_eq (by ring))))).smul _

theorem baseGen_localFam (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ G) {θ : ℝ} (hθ : |θ| ≤ 1) :
    LocalFam 𝒳 (thicken (termSupp r₀ Z) (48 * (L / n))) (G * (3 * (b + ε))) (baseGen H 𝒯 Z hn hw τ c θ) := by
  have h1 := LocalFam.sum univ fun a (_ : a ∈ univ) =>
    ((hG θ hθ).push_localFam (hτ a) (H.term_localFam Z)).smul (c a)
  refine (h1.mono Subset.rfl ?_).congr fun x => rfl
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (add_nonneg H.b_nonneg H.ε_nonneg))

/-- A bound for the entire extension of the base generator. -/
def baseBound (𝒯 : Finset (Finset (Site L))) (b T G : ℝ) : ℝ := G * (Real.exp (4 * T * pathSize 𝒯 b) ^ 16 * b)

theorem baseGen_entire (hZ : Z ∉ 𝒯) (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G) (x : 𝒳.Cfg) :
    Entire (baseBound 𝒯 b T G) fun θ => baseGen H 𝒯 Z hn hw τ c θ x := by
  have hb := H.b_nonneg
  have hp : 0 ≤ pathSize 𝒯 b := by unfold pathSize; positivity
  have h1 : ∀ a ∈ (univ : Finset (Fin m)),
    Entire (‖c a‖ * (Real.exp (4 * T * pathSize 𝒯 b) ^ 16 * b)) fun θ =>
      c a • (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z) := fun a _ => by
    refine
      ((entire_push_path H hn hw hZ x (τ a) 16 ((Entire.const _).mono (H.norm_term_le x Z))).mono ?_).smul
        (c a)
    have := hτ a
    gcongr
  refine (Entire.sum univ h1).mono ?_
  rw [← sum_mul, baseBound]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Base

end Path

section Generator

open BlockFrame

/-! ### The interaction picture for two generators -/

section Interaction
variable {n : Type*} [Fintype n] [DecidableEq n] {g g₀ : ℝ → Matrix n n ℂ}

/-- The generator of the relative propagator. -/
def interGen (g g₀ : ℝ → Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ := prop g₀ θ * (g θ - g₀ θ) * propInv g₀ θ

theorem continuous_propInv (hg : Continuous g) : Continuous (propInv g) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_propInv hg t).continuousAt

theorem continuous_interGen (hg : Continuous g) (hg₀ : Continuous g₀) : Continuous (interGen g g₀) :=
  ((continuous_prop hg₀).mul (hg.sub hg₀)).mul (continuous_propInv hg₀)

/-- **The relative propagator.** -/
theorem prop_interGen (hg : Continuous g) (hg₀ : Continuous g₀) (t : ℝ) :
    prop (interGen g g₀) t = prop g t * propInv g₀ t := by
  have h1 := prop_unique (X := fun s => prop g s * propInv g₀ s) (continuous_interGen hg hg₀) (fun s => by
    refine ((hasDerivAt_prop hg s).mul (hasDerivAt_propInv hg₀ s)).congr_deriv ?_
    have e : prop g s * propInv g₀ s * interGen g g₀ s =
        prop g s * (propInv g₀ s * prop g₀ s) * (g s - g₀ s) * propInv g₀ s := by
      rw [interGen]; simp only [Matrix.mul_assoc]
    rw [e, propInv_mul_prop hg₀, Matrix.mul_one]
    noncomm_ring) t
  beta_reduce at h1
  rw [prop_zero, propInv_zero, Matrix.mul_one, Matrix.one_mul] at h1
  exact h1.symm

theorem propInv_interGen (hg : Continuous g) (hg₀ : Continuous g₀) (t : ℝ) :
    propInv (interGen g g₀) t = prop g₀ t * propInv g t := by
  have h1 := propInv_mul_prop (continuous_interGen hg hg₀) t
  have h2 : prop (interGen g g₀) t * (prop g₀ t * propInv g t) = 1 := by
    rw [prop_interGen hg hg₀]
    calc _ = prop g t * (propInv g₀ t * prop g₀ t) * propInv g t := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [propInv_mul_prop hg₀, Matrix.mul_one, prop_mul_propInv hg]
  calc _ = propInv (interGen g g₀) t * (prop (interGen g g₀) t * (prop g₀ t * propInv g t)) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end Interaction

/-- A letter `p` multiplied from both sides with one plus small word sums, minus the letter itself. -/
theorem NearWords.sandwich {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L}
    {q ρ : ℕ} [NeZero q] {A Λ μ P M δ C : ℝ} {E E' p : 𝒳.Cfg → Op W q} (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hC : 1 ≤ C)
    (hP0 : 0 ≤ P) (hP : P ≤ 1 / 2) (hM0 : 0 ≤ M) (hM : M ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (h1 : NearWords 𝒳 pos ρ A Λ μ (2 * P) M δ E) (h2 : NearWords 𝒳 pos ρ A Λ μ (2 * P) M δ E')
    (hp : NearWords 𝒳 pos ρ A Λ μ (C * Λ) μ 0 p) (hpn : ∀ x, ‖p x‖ ≤ C) :
    NearWords 𝒳 pos ρ A Λ μ (6 * (C * Λ) * P) (3 * M * μ) (5 * (C * Λ) * δ)
      fun x => (1 + E' x) * p x * (1 + E x) - p x := by
  have hC0 : 0 ≤ C := by linarith
  have w1 := h2.mul_of_norm_le hΛ hμ hp hpn
  have w2 := hp.mul_of_norm_le hΛ hμ h1 fun x => h1.norm_le hΛ x
  have w3 := h2.mul_of_norm_le hΛ hμ w2 (G := C * (2 * P + δ)) fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (hpn x) (h1.norm_le hΛ x) (norm_nonneg _) hC0)
  have hCΛ : 1 ≤ C * Λ := one_le_mul_of_one_le_of_one_le hC hΛ
  have hCC : C ≤ C * Λ := le_mul_of_one_le_right hC0 hΛ
  refine (((w1.add w2).add w3).mono ?_ ?_ ?_).congr fun x => by noncomm_ring
  · have h4 : 2 * P * (C * Λ * (2 * P)) ≤ 1 * (C * Λ * (2 * P)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  · have h4 : M * (μ * M) ≤ 1 * (μ * M) := mul_le_mul_of_nonneg_right hM (by positivity)
    nlinarith
  · have h4 : δ * C ≤ δ * (C * Λ) := mul_le_mul_of_nonneg_left hCC hδ0
    have h5 : 2 * P * (C * Λ * δ) ≤ 1 * (C * Λ * δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 : δ * (C * (2 * P + δ)) ≤ δ * (C * Λ * 2) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hCC (by linarith) (by positivity) (by positivity)) hδ0
    nlinarith

variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)}
  {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
  {T η G : ℝ} {ρ : ℕ} {A Λ μ : ℝ}

/-! ### The generator of a step as a word sum -/

variable (𝒯 Z τ c) in
/-- The generator of a step with the average over the real times replaced by a finite sum. -/
def sumGen (θ : ℝ) (x : 𝒳.Cfg) : Op (Site L) q :=
  ∑ a, c a • evo (GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) univ) (τ a) ((H.H x).term Z)

/-- The error in `sumGen_words`. -/
def evoError (𝒯 : Finset (Finset (Site L))) (b ε T : ℝ) (K N : ℕ) : ℝ :=
  propError K N 0 0 (1 + T * ((#𝒯 + 1) * (32 * (Real.exp (8 * T * ((#𝒯 + 1) * (b + ε))) ^ 16 * (b + ε)))))

theorem propError_mono_right {K N : ℕ} {δ δ' Mₑ Mₑ' : ℝ} (h0 : 0 ≤ Mₑ) (h : Mₑ ≤ Mₑ') :
    propError K N δ δ' Mₑ ≤ propError K N δ δ' Mₑ' := by
  unfold propError; gcongr

theorem propError_nonneg {K N : ℕ} {δ δ' Mₑ : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hM : 0 ≤ Mₑ) :
    0 ≤ propError K N δ δ' Mₑ := by
  unfold propError; positivity

/-- **The generator of a step.** Its difference from the base generator is a small word sum: every word
contains at least one small letter. -/
theorem sumGen_words (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η) (hτ : ∀ a, |τ a| ≤ T)
    (hc : ∑ a, ‖c a‖ ≤ G) (hρ : r₀ + 192 * (L / n) ≤ ρ) (hA : 300 * (b + ε) ≤ A * η) (hA1 : 1 ≤ A)
      (hΛ : 1 ≤ Λ)
    (hμ : 0 ≤ μ) {P : ℝ} (hP : T * ((#𝒯 + 1) * (η * Λ)) ≤ P) (hP2 : P ≤ 1 / 2) {N : ℕ}
    (hM : (N + 1) * ((#𝒯 + 1) * μ) ≤ 1 / 2) {K : ℕ} (hδ : evoError 𝒯 b ε T K N ≤ 1) {θ : ℝ} (hθ : |θ| ≤ 1) :
    NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ (G * (6 * ((3 * (b + ε) + 1) * Λ) * P))
      (m * (6 * (N + 1) * ((#𝒯 + 1) * μ) * μ)) (G * (5 * ((3 * (b + ε) + 1) * Λ) * evoError 𝒯 b ε T K N))
      fun x => sumGen H 𝒯 Z τ c θ x - baseGen H 𝒯 Z hn hw τ c θ x := by
  have hb := H.b_nonneg
  have hε := H.ε_nonneg
  set C : ℝ := 3 * (b + ε) + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hg := hG θ hθ
  have hT := hg.T_nonneg
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hT (mul_nonneg (by positivity) (mul_nonneg hg.η_pos.le hΛ0))) hP
  have hcard : ((#(pathFam H 𝒯 Z hθ).terms : ℕ) : ℝ) ≤ #𝒯 + 1 := by exact_mod_cast card_insert_le Z 𝒯
  set δ := evoError 𝒯 b ε T K N with hδdef
  have hδ0 : 0 ≤ δ := propError_nonneg le_rfl le_rfl (by positivity)
  set M : ℝ := 2 * ((N + 1) * ((#𝒯 + 1) * μ)) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM1 : M ≤ 1 := by rw [hMdef]; linarith
  -- the words of one evolution
  have hone : ∀ a ∈ (univ : Finset (Fin m)),
    NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ (‖c a‖ * (6 * (C * Λ) * P))
      (3 * M * μ) (‖c a‖ * (5 * (C * Λ) * δ)) fun x => c a •
        (evo (GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) univ) (τ a) ((H.H x).term Z) -
          (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z)) := fun a _ => by
    obtain ⟨E, E', h1, h2, h3⟩ := hg.exists_evo_words (N := N) hρ hA hΛ hμ
      ((by gcongr; exact mul_nonneg hg.η_pos.le hΛ0 : T * (#(pathFam H 𝒯 Z hθ).terms * (η * Λ)) ≤
        T * ((#𝒯 + 1) * (η * Λ))).trans hP) hP2
      ((by gcongr : (N + 1 : ℝ) * (#(pathFam H 𝒯 Z hθ).terms * μ) ≤ (N + 1) * ((#𝒯 + 1) * μ)).trans hM) K
        (hτ a)
    have herr : propError K N 0 0 ((pathFam H 𝒯 Z hθ).relBound T) ≤ δ := by
      refine propError_mono_right (by linarith [TermFam.one_le_relBound (𝓗 := pathFam H 𝒯 Z hθ) hT]) ?_
      unfold TermFam.relBound TermFam.strength
      gcongr
    have hcount : 2 * ((N + 1 : ℝ) * (#(pathFam H 𝒯 Z hθ).terms * μ)) ≤ M := by rw [hMdef]; gcongr
    replace h1 := h1.mono le_rfl hcount herr
    replace h2 := h2.mono le_rfl hcount herr
    -- the letter without an event
    have hp := hg.push_localFam (hτ a) (H.term_localFam Z)
    have hd : DiamLE (thicken (termSupp r₀ Z) (48 * (L / n))) ρ :=
      ((termSupp_diamLE r₀ Z).thicken _).mono (by omega)
    have hpn : ∀ x, ‖(torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z)‖ ≤ C :=
      fun x =>
      (hp.norm_le x).trans (by rw [hC]; linarith)
    have hpw : NearWords 𝒳 (id : Site L → Site L) ρ A Λ μ (C * Λ) μ 0 fun x =>
        (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z) :=
      (Words.ofLocal hp hd (by linarith) hpn (by nlinarith)).near
    exact (NearWords.sandwich hΛ hμ hC1 hP0 hP2 hM0 hM1 hδ0 hδ h1 h2 hpw hpn).smul (c a) |>.congr fun x => by
      have h4 : evo (GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) univ) (τ a) ((H.H x).term Z) = (1 + E' x) *
        (torus L n r₀ w hn hw).push (pathTerm H 𝒯 Z θ x) 16 (τ a) ((H.H x).term Z) * (1 + E x) := h3 x _
      rw [h4]
  refine ((NearWords.sum univ hone).mono ?_ (le_of_eq ?_) ?_).congr fun x => ?_
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hMdef]; ring
  · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [sumGen, baseGen, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => (smul_sub _ _ _).symm

end Generator

section Relative

open BlockFrame
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)}
  {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
  {T η G : ℝ} {ρ : ℕ} {A Λ Λ' μ : ℝ}

/-! ### The base step -/

variable (𝒯 Z) in
/-- The generator of the exact step. -/
def exactGen (ν : ℝ → ℂ) (θ : ℝ) (x : 𝒳.Cfg) : Op (Site L) q :=
  stepGen ν (∑ Y ∈ 𝒯, (H.H x).term Y) ((H.H x).term Z) θ

variable (n Z) in
/-- The sites of the base step. -/
def baseSet (r₀ : ℕ) : Finset (Site L) := thicken (termSupp r₀ Z) (48 * (L / n))

/-- A bound for the digit norms of the base step and of its inverse. -/
def baseSize (b ε G : ℝ) : ℝ := Real.exp (G * (3 * (b + ε)))

theorem continuous_exactGen {ν : ℝ → ℂ} (hν : RapidKernel ν) (x : 𝒳.Cfg) :
    Continuous fun θ => exactGen H 𝒯 Z ν θ x :=
  continuous_stepGen hν (ThermalBlocks.isHermitian_sum_terms (H.H x) 𝒯) ((H.H x).hermitian Z)

theorem one_le_baseSize (H : InputHam 𝒳 q r₀ b ε) (hG0 : 0 ≤ G) : 1 ≤ baseSize b ε G :=
  Real.one_le_exp (mul_nonneg hG0 (mul_nonneg (by norm_num) (add_nonneg H.b_nonneg H.ε_nonneg)))

theorem continuous_baseGen (hZ : Z ∉ 𝒯) (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G) (x : 𝒳.Cfg) :
    Continuous fun θ => baseGen H 𝒯 Z hn hw τ c θ x := (baseGen_entire H hn hw hZ hτ hc x).continuous

/-- **The base step as a local gate**, with the parameter `θ`. The gate is the inverse of the base step. -/
theorem baseGates (hZ : Z ∉ 𝒯) (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η)
    (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    LocalGates 𝒳 (fun _ : Unit => baseSet Z n r₀) (baseSize b ε G)
      (fun _ x => propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ)
      (fun _ x => prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ) := by
  have h := LocalFam.prop (𝒜 := baseGen H 𝒯 Z hn hw τ c) (fun s hs => baseGen_localFam H hn hw hG hτ hc hs)
    (fun s x => baseGen_supp H hn hw s x) (continuous_baseGen H hn hw hZ hτ hc) hθ
  exact ⟨fun _ => h.2, fun _ => h.1, fun _ x => propInv_mul_prop (continuous_baseGen H hn hw hZ hτ hc x) θ,
    fun _ x => prop_mul_propInv (continuous_baseGen H hn hw hZ hτ hc x) θ⟩

/-- One gate reaches at most the distance given by its diameter. -/
theorem spread_single {S : Finset (Site L)} {d : ℕ} (hS : DiamLE S d) (W : Finset (Site L)) :
    LocalGates.spread (fun _ : Unit => S) [()] W ⊆ thicken W d := by
  unfold LocalGates.spread LocalGates.hits
  by_cases h : Disjoint S W
  · have e : reached (fun _ : Unit => S) (fun _ => False) [()] W = [] := by simp [reached, h]
    rw [e, suppUnion_nil, union_empty]; exact subset_thicken _ _
  · have e : reached (fun _ : Unit => S) (fun _ => False) [()] W = [()] := by simp [reached, h]
    rw [e, suppUnion_cons, suppUnion_nil, union_empty]
    exact union_subset (subset_thicken _ _) (hS.subset_thicken h)

/-! ### The relative generator -/

/-- **The relative generator as a word sum.** -/
theorem interGen_words {ν : ℝ → ℂ} (hZ : Z ∉ 𝒯) (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η)
    (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G) {e₀ : ℝ}
    (he : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖exactGen H 𝒯 Z ν θ x - sumGen H 𝒯 Z τ c θ x‖ ≤ e₀)
    (hρ : r₀ + 192 * (L / n) ≤ ρ) (hA : 300 * (b + ε) ≤ A * η) (hA1 : 1 ≤ A)
    (hΛ' : 1 ≤ Λ') (hΛ : baseSize b ε G ^ 2 * Λ' ≤ Λ) (hμ : 0 ≤ μ) {P : ℝ} (hP : T * ((#𝒯 + 1) * (η * Λ)) ≤ P)
    (hP2 : P ≤ 1 / 2) {N : ℕ} (hM : (N + 1) * ((#𝒯 + 1) * μ) ≤ 1 / 2) {K : ℕ} (hδ : evoError 𝒯 b ε T K N ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (r₀ + 96 * (L / n))) (A * baseSize b ε G ^ 2) Λ' μ
      (G * (6 * ((3 * (b + ε) + 1) * Λ) * P)) (m * (6 * (N + 1) * ((#𝒯 + 1) * μ) * μ))
      (baseSize b ε G ^ 2 * (e₀ + G * (5 * ((3 * (b + ε) + 1) * Λ) * evoError 𝒯 b ε T K N)))
      fun x => interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ := by
  have hG0 : 0 ≤ G := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  have hβ := one_le_baseSize H hG0
  set β := baseSize b ε G with hβdef
  have hβ2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ
  have hθ1 : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
  have hΛ1 : 1 ≤ Λ := (one_le_mul_of_one_le_of_one_le hβ2 hΛ').trans hΛ
  have hd : DiamLE (baseSet Z n r₀) (r₀ + 96 * (L / n)) :=
    ((termSupp_diamLE r₀ Z).thicken _).mono (by omega)
  have hgates := baseGates H hn hw hZ hG hτ hc hθ
  have h1 := (sumGen_words H hn hw hG hτ hc hρ hA hA1 hΛ1 hμ hP hP2 hM hδ hθ1).trans
    (g := fun x => exactGen H 𝒯 Z ν θ x - baseGen H 𝒯 Z hn hw τ c θ x) (δ' := e₀) fun x => by
      rw [sub_sub_sub_cancel_right]; exact he θ hθ x
  have hlen : ∀ W, (LocalGates.hits (fun _ : Unit => baseSet Z n r₀) [()] W).length ≤ 1 := fun W =>
    (reached_sublist _ _ _ _).length_le
  have hnormle : ∀ (l : List Unit), l.length ≤ 1 → ∀ x : 𝒳.Cfg, (l.map fun _ =>
      ‖prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖ *
        ‖propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖).prod ≤
        β ^ 2 := fun l hl x => by
    have h2 : ‖prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖ *
        ‖propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖ ≤ β ^ 2 := by
      rw [sq]
      exact mul_le_mul ((hgates.inv ()).norm_le x) ((hgates.op ()).norm_le x) (norm_nonneg _) (by linarith)
    match l, hl with
    | [], _ => simpa using hβ2
    | [_], _ => simpa using h2
    | _ :: _ :: _, hl => simp at hl
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (he θ hθ (fun _ => false, fun _ => false))
  have hδ0 : 0 ≤ evoError 𝒯 b ε T K N := by
    have hb := H.b_nonneg
    have hε := H.ε_nonneg
    have hT := (hG θ hθ1).T_nonneg
    exact propError_nonneg le_rfl le_rfl (by positivity)
  have h3 := NearWords.conj_gates hgates [()] (m := 1) (Λ' := Λ') hβ hβ2 (fun W _ => spread_single hd W)
    (fun W _ => hlen W) (fun W _ x => hnormle _ (hlen W) x) (fun x => hnormle [()] le_rfl x)
    (by have hb := H.b_nonneg; have hε := H.ε_nonneg; positivity) (by linarith) hΛ h1
  refine (h3.mono le_rfl le_rfl le_rfl).congr fun x => ?_
  simp only
    [List.map_cons, List.map_nil, gprod_cons, gprod_nil, ginv_cons, ginv_nil, Matrix.one_mul, Matrix.mul_one]
  rfl

/-! ### The entire approximation of the relative generator -/

/-- The bound for the entire approximation. -/
def interBound (𝒯 : Finset (Finset (Site L))) (b T G : ℝ) (K₀ : ℕ) : ℝ :=
  K₀ * (2 * (1 + baseBound 𝒯 b T G)) ^ K₀ * (G * (Real.exp (2 * T * pathSize 𝒯 b) * b) + baseBound 𝒯 b T G) *
    (K₀ * (2 * (1 + baseBound 𝒯 b T G)) ^ K₀) + 1

theorem exists_entire_interGen {ν : ℝ → ℂ} (hZ : Z ∉ 𝒯)
    (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η)
    (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G) {e₀ : ℝ}
    (he : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖exactGen H 𝒯 Z ν θ x - sumGen H 𝒯 Z τ c θ x‖ ≤ e₀) (K₀ : ℕ) {e₁ : ℝ}
    (he₁ : (1 + G * b) ^ K₀ / K₀.factorial * Real.exp (1 + G * b) < e₁) (he1 : e₁ ≤ 1) (x : 𝒳.Cfg) :
    ∃ B : ℝ → Op (Site L) q, Entire (interBound 𝒯 b T G K₀) B ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ - B θ‖ ≤
        baseSize b ε G ^ 2 * e₀ + 6 * (G * b) * baseSize b ε G * e₁ := by
  have hb := H.b_nonneg
  have hG0 : 0 ≤ G := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  have hp : 0 ≤ pathSize 𝒯 b := by unfold pathSize; positivity
  have hBB : 0 ≤ baseBound 𝒯 b T G := by unfold baseBound; positivity
  have hβ := one_le_baseSize H hG0
  set β := baseSize b ε G with hβdef
  have hent := baseGen_entire H hn hw hZ hτ hc x
  -- the base generator is bounded for all real parameters
  have hbase : ∀ s, ‖baseGen H 𝒯 Z hn hw τ c s x‖ ≤ G * b := fun s => by
    refine (norm_sum_le_of_le _ fun a _ => (?_ : _ ≤ ‖c a‖ * b)).trans ?_
    · rw [norm_smul, norm_push _ (pathTerm_isHermitian H 𝒯 Z s x)]
      exact mul_le_mul_of_nonneg_left (H.norm_term_le x Z) (norm_nonneg _)
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc hb
  have hsum : ∀ s, ‖sumGen H 𝒯 Z τ c s x‖ ≤ G * b := fun s => by
    refine (norm_sum_le_of_le _ fun a _ => (?_ : _ ≤ ‖c a‖ * b)).trans ?_
    · rw [norm_smul, norm_evo (GibbsDepth.Words.ham_isHermitian (pathTerm_isHermitian H 𝒯 Z s x) _)]
      exact mul_le_mul_of_nonneg_left (H.norm_term_le x Z) (norm_nonneg _)
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc hb
  have hη : 0 < e₁ - (1 + G * b) ^ K₀ / K₀.factorial * Real.exp (1 + G * b) := by linarith
  have hα : 1 ≤ 1 + G * b := by have := mul_nonneg hG0 hb; linarith
  obtain ⟨g₁, a1, a2⟩ := exists_entire_prop (hent.mono (by linarith : _ ≤ 1 + baseBound 𝒯 b T G)) hα
    (fun s => (hbase s).trans (by linarith)) (by linarith) K₀ hη
  obtain ⟨g₂, b1, b2⟩ := exists_entire_propInv (hent.mono (by linarith : _ ≤ 1 + baseBound 𝒯 b T G)) hα
    (fun s => (hbase s).trans (by linarith)) (by linarith) K₀ hη
  simp only [add_sub_cancel] at a2 b2
  have hsument : Entire (G * (Real.exp (2 * T * pathSize 𝒯 b) * b)) fun θ => sumGen H 𝒯 Z τ c θ x := by
    have h1 : ∀ a ∈ (univ : Finset (Fin m)), Entire (‖c a‖ * (Real.exp (2 * T * pathSize 𝒯 b) * b)) fun θ =>
        c a • evo (GibbsDepth.Words.ham (pathTerm H 𝒯 Z θ x) univ) (τ a) ((H.H x).term Z) := fun a _ => by
      refine ((entire_evo_path H hZ x univ ((Entire.const _).mono (H.norm_term_le x Z)) (τ a)).mono ?_).smul
        (c a)
      have := hτ a
      gcongr
    refine (Entire.sum univ h1).mono ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨fun θ => g₁ θ * (sumGen H 𝒯 Z τ c θ x - baseGen H 𝒯 Z hn hw τ c θ x) * g₂ θ,
    ((a1.mul (hsument.sub hent)).mul b1).mono (by rw [interBound]; linarith), fun θ hθ => ?_⟩
  have hgates := baseGates H hn hw hZ hG hτ hc hθ
  have p1 : ‖prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖ ≤ β := (hgates.inv ()).norm_le x
  have p2 : ‖propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ‖ ≤ β := (hgates.op ()).norm_le x
  have c1 := a2 θ hθ
  have c2 := b2 θ hθ
  have c3 := he θ hθ x
  have c4 : ‖sumGen H 𝒯 Z τ c θ x - baseGen H 𝒯 Z hn hw τ c θ x‖ ≤ 2 * (G * b) :=
    (norm_sub_le _ _).trans (by linarith [hsum θ, hbase θ])
  have hGb : 0 ≤ G * b := by positivity
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans c3
  have he10 : 0 ≤ e₁ := (norm_nonneg _).trans c1
  beta_reduce
  rw [interGen]
  generalize prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ = P₁ at *
  generalize propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) θ = P₂ at *
  generalize sumGen H 𝒯 Z τ c θ x = X at *
  generalize baseGen H 𝒯 Z hn hw τ c θ x = X₀ at *
  generalize exactGen H 𝒯 Z ν θ x = X₁ at *
  have e : P₁ * (X₁ - X₀) * P₂ - g₁ θ * (X - X₀) * g₂ θ =
      P₁ * (X₁ - X) * P₂ + (P₁ - g₁ θ) * (X - X₀) * P₂ + g₁ θ * (X - X₀) * (P₂ - g₂ θ) := by noncomm_ring
  have hg1 : ‖g₁ θ‖ ≤ β + e₁ := by
    have : g₁ θ = P₁ - (P₁ - g₁ θ) := by abel
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add p1 c1)
  have m3 : ∀ {A B C : Op (Site L) q} {x y z : ℝ}, ‖A‖ ≤ x → ‖B‖ ≤ y → ‖C‖ ≤ z → ‖A * B * C‖ ≤ x * y * z :=
    fun {A B C x y z} hA hB hC => (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))) hC (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hA) ((norm_nonneg _).trans hB)))
  rw [e]
  refine (norm_add₃_le.trans (add_le_add (add_le_add (m3 p1 c3 p2) (m3 c1 c4 p2)) (m3 hg1 c4 c2))).trans ?_
  have h5 : (β + e₁) * (2 * (G * b)) * e₁ ≤ (2 * β) * (2 * (G * b)) * e₁ := by gcongr; linarith
  nlinarith

end Relative

section Step

open BlockFrame
variable {L : ℕ} [NeZero L] {𝒳 : Bits L} {q r₀ : ℕ} [NeZero q] {b ε : ℝ} (H : InputHam 𝒳 q r₀ b ε)
  {𝒯 : Finset (Finset (Site L))} {Z : Finset (Site L)}
  {n w : ℕ} (hn : 1 ≤ n) (hw : 2 * (r₀ + w) ≤ L / n) {m : ℕ} {τ : Fin m → ℝ} {c : Fin m → ℂ}
  {T η G : ℝ} {ρ : ℕ} {A Λ Λ' μ : ℝ}

/-! ### The step as a word sum times the base step -/

/-- The parameters of the word sum for one step. -/
structure StepParams (𝒯 : Finset (Finset (Site L))) (b ε T η G Λ Λ' μ e₀ e₁ P : ℝ) (m N K N₂ : ℕ) : Prop where
  one_le_Λ' : 1 ≤ Λ'
  Λ_le : baseSize b ε G ^ 2 * Λ' ≤ Λ
  μ_nonneg : 0 ≤ μ
  P_le : T * ((#𝒯 + 1) * (η * Λ)) ≤ P
  P_half : P ≤ 1 / 2
  count : (N + 1) * ((#𝒯 + 1) * μ) ≤ 1 / 2
  evo_error : evoError 𝒯 b ε T K N ≤ 1
  e₁_le : e₁ ≤ 1
  size : G * (6 * ((3 * (b + ε) + 1) * Λ) * P) + baseSize b ε G ^ 2 *
    (e₀ + G * (5 * ((3 * (b + ε) + 1) * Λ) * evoError 𝒯 b ε T K N)) ≤ 1 / 2
  count₂ : (N₂ + 1) * (m * (6 * (N + 1) * ((#𝒯 + 1) * μ) * μ)) ≤ 1 / 2
  approx : baseSize b ε G ^ 2 * e₀ + 6 * (G * b) * baseSize b ε G * e₁ ≤ 1 / 2

/-- The error of the word sum for one step. -/
def stepError (𝒯 : Finset (Finset (Site L))) (b ε T G Λ e₀ e₁ : ℝ) (N K N₂ K₂ K₀ : ℕ) : ℝ :=
  propError K₂ N₂ (baseSize b ε G ^ 2 * (e₀ + G * (5 * ((3 * (b + ε) + 1) * Λ) * evoError 𝒯 b ε T K N)))
    (baseSize b ε G ^ 2 * e₀ + 6 * (G * b) * baseSize b ε G * e₁) (interBound 𝒯 b T G K₀)

/-- **One step.** The exact step is one plus a small word sum times the base step, and the same holds for the
inverse. The base step is strictly local. -/
theorem exists_step_words {ν : ℝ → ℂ} (hν : RapidKernel ν) (hZ : Z ∉ 𝒯)
    (hG : ∀ θ (hθ : |θ| ≤ 1), (pathFam H 𝒯 Z hθ).Good hn hw T η) (hτ : ∀ a, |τ a| ≤ T) (hc : ∑ a, ‖c a‖ ≤ G)
    {e₀ : ℝ} (he : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖exactGen H 𝒯 Z ν θ x - sumGen H 𝒯 Z τ c θ x‖ ≤ e₀)
    (hρ : r₀ + 192 * (L / n) ≤ ρ) (hA : 300 * (b + ε) ≤ A * η) (hA1 : 1 ≤ A) {e₁ P : ℝ} {N K N₂ K₀ : ℕ}
    (hp : StepParams 𝒯 b ε T η G Λ Λ' μ e₀ e₁ P m N K N₂)
    (he₁ : (1 + G * b) ^ K₀ / K₀.factorial * Real.exp (1 + G * b) < e₁) (K₂ : ℕ) :
    NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (r₀ + 96 * (L / n))) (A * baseSize b ε G ^ 2) Λ' μ
        (2 * (G * (6 * ((3 * (b + ε) + 1) * Λ) * P)))
        (2 * ((N₂ + 1) * (m * (6 * (N + 1) * ((#𝒯 + 1) * μ) * μ))))
        (stepError 𝒯 b ε T G Λ e₀ e₁ N K N₂ K₂ K₀)
        (fun x => prop (fun s => exactGen H 𝒯 Z ν s x) 1 * propInv (fun s => baseGen H 𝒯 Z hn hw τ c s x) 1 -
          1) ∧
      NearWords 𝒳 (id : Site L → Site L) (ρ + 2 * (r₀ + 96 * (L / n))) (A * baseSize b ε G ^ 2) Λ' μ
        (2 * (G * (6 * ((3 * (b + ε) + 1) * Λ) * P)))
        (2 * ((N₂ + 1) * (m * (6 * (N + 1) * ((#𝒯 + 1) * μ) * μ))))
        (stepError 𝒯 b ε T G Λ e₀ e₁ N K N₂ K₂ K₀)
        (fun x => prop (fun s => baseGen H 𝒯 Z hn hw τ c s x) 1 * propInv (fun s => exactGen H 𝒯 Z ν s x) 1 -
          1) := by
  have hb := H.b_nonneg
  have hε := H.ε_nonneg
  have hG0 : 0 ≤ G := (sum_nonneg fun _ _ => norm_nonneg _).trans hc
  have hT := (hG 0 (by simp)).T_nonneg
  have hη := (hG 0 (by simp)).η_pos
  have hβ := one_le_baseSize H hG0
  have hμ := hp.μ_nonneg
  have hΛ0 : 0 ≤ Λ := by
    have := hp.one_le_Λ'
    exact le_trans (by positivity) hp.Λ_le
  have hP0 : 0 ≤ P := le_trans (by positivity) hp.P_le
  have hev : 0 ≤ evoError 𝒯 b ε T K N := propError_nonneg le_rfl le_rfl (by positivity)
  have he0 : 0 ≤ e₀ := (norm_nonneg _).trans (he 0 ⟨le_rfl, zero_le_one⟩ (fun _ => false, fun _ => false))
  have he10 : 0 ≤ e₁ := le_trans (by positivity) he₁.le
  have hIB : 1 ≤ interBound 𝒯 b T G K₀ := by
    have h1 : 0 ≤ baseBound 𝒯 b T G := by unfold baseBound; positivity
    unfold interBound
    have h2 : 0 ≤ K₀ * (2 * (1 + baseBound 𝒯 b T G)) ^ K₀ * (G * (Real.exp (2 * T * pathSize 𝒯 b) * b) +
      baseBound 𝒯 b T G) * (K₀ * (2 * (1 + baseBound 𝒯 b T G)) ^ K₀) := by positivity
    linarith
  -- the relative generator, its words and its entire approximation
  have hwords : ∀ s ∈ Set.Icc (0 : ℝ) 1, _ := fun s hs => interGen_words H hn hw hZ hG hτ hc he hρ hA hA1
    hp.one_le_Λ' hp.Λ_le hμ hp.P_le hp.P_half hp.count hp.evo_error hs
  choose! B hB1 hB2 using fun x => exists_entire_interGen H hn hw hZ hG hτ hc he K₀ he₁ hp.e₁_le x
  have hcont : ∀ x, Continuous fun s =>
      interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) s := fun x =>
    continuous_interGen (continuous_exactGen H hν x) (continuous_baseGen H hn hw hZ hτ hc x)
  have hδ0 : 0 ≤ baseSize b ε G ^ 2 * (e₀ + G * (5 * ((3 * (b + ε) + 1) * Λ) * evoError 𝒯 b ε T K N)) := by
    positivity
  have hB3 : ∀ x, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖B x s‖ ≤ 1 := fun x s hs => by
    have h1 := (hwords s hs).norm_le hp.one_le_Λ' x
    have h2 := hB2 x s hs
    have e : B x s = interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) s -
        (interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) s - B x s) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hp.size, hp.approx]
  have h1 := NearWords.prop_sub_one (N := N₂)
    (𝒜 := fun s x => interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) s)
    (ℬ := fun s x => B x s) hp.one_le_Λ' hμ (by positivity)
      (by positivity) hδ0 hp.size hp.count₂ hwords hcont hIB
    hB1 (by positivity) hB2 hB3 K₂
  have h2 := NearWords.propInv_sub_one (N := N₂)
    (𝒜 := fun s x => interGen (fun s => exactGen H 𝒯 Z ν s x) (fun s => baseGen H 𝒯 Z hn hw τ c s x) s)
    (ℬ := fun s x => B x s) hp.one_le_Λ' hμ (by positivity)
      (by positivity) hδ0 hp.size hp.count₂ hwords hcont hIB
    hB1 (by positivity) hB2 hB3 K₂
  refine ⟨h1.congr fun x => ?_, h2.congr fun x => ?_⟩
  · exact congrArg (· - 1) (prop_interGen (continuous_exactGen H hν x)
      (continuous_baseGen H hn hw hZ hτ hc x) 1).symm
  · exact congrArg (· - 1) (propInv_interGen (continuous_exactGen H hν x)
      (continuous_baseGen H hn hw hZ hτ hc x) 1).symm

end Step

end LocalExpectations
