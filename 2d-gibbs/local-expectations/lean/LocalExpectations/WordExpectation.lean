import LocalExpectations.LocalWords

/-!
# Vacuum expectations of word sums

The mean of a local operator in a branch vector is a quotient of two vacuum expectations of word sums. This file
turns such an expectation into the form that a program evaluates. The hypothesis `GridBound` says that the vacuum
amplitude of every word with at most `N` letters is a sum of `m` products of `N'` scalar local functions
(`GridAmplitude.lean`).

* `LocalSum.sum`: finite sums of local computations.
* `NearWords.exists_localSum`: the expectation of a word sum, up to the error of the words with more than `N`
  letters.
* `NearWords.factors`: an ordered product of factors `1 + F` with small word sums `F`.
* `abs_div_sub_le`: the error of the quotient.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

section Sums
variable {L : ℕ} {𝒳 : Bits L} {ρ : ℕ} {A P P' : ℝ} {m N : ℕ}

theorem LocalSum.of_fintype {ι : Type*} [Fintype ι] {f : 𝒳.Cfg → ℂ} (c : ι → ℂ)
    (F : ι → Fin N → ScalarLetter 𝒳 ρ A) (hc : ∀ i, ‖c i‖ ≤ P) (hf : ∀ x, f x = ∑ i, c i * ∏ j, (F i j).fn x) :
    LocalSum 𝒳 ρ A P (Fintype.card ι) N f := by
  let e := Fintype.equivFin ι
  refine ⟨fun i => c (e.symm i), fun i => F (e.symm i), fun i => hc _, fun x => ?_⟩
  rw [hf x, e.symm.sum_comp fun i => c i * ∏ j, (F i j).fn x]

/-- **Finite sums of local computations** with numbers as coefficients. -/
theorem LocalSum.sum {n : ℕ} {f : Fin n → 𝒳.Cfg → ℂ} (h : ∀ i, LocalSum 𝒳 ρ A P m N (f i)) {c : Fin n → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ P') (hP : 0 ≤ P) :
    LocalSum 𝒳 ρ A (P' * P) (n * m) N fun x => ∑ i, c i * f i x := by
  choose a F ha hF using h
  have h1 := LocalSum.of_fintype (ι := Fin n × Fin m) (P := P' * P) (f := fun x => ∑ i, c i * f i x)
    (fun p => c p.1 * a p.1 p.2) (fun p => F p.1 p.2) (fun p => by
      rw [norm_mul]
      exact mul_le_mul (hc _) (ha _ _) (norm_nonneg _) ((norm_nonneg _).trans (hc p.1))) fun x => by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [hF i x, mul_sum]
      exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1

end Sums

section Words
variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ : ℕ} [NeZero q]
  {A Λ μ P M δ : ℝ}

/-- **The conclusion of the grid**: the vacuum amplitude of a word with at most `N` letters is a sum of `m` products
of `N'` scalar local functions. -/
def GridBound (𝒳 : Bits L) (pos : W → Site L) (q : ℕ) [NeZero q] (ρ : ℕ) (A : ℝ) (N : ℕ) (ρ' : ℕ) (A' : ℝ)
    (m N' : ℕ) : Prop :=
  ∀ l : List (Letter 𝒳 pos q ρ A), l.length ≤ N → LocalSum 𝒳 ρ' A' 1 m N' fun x => Letter.prod l x 0 0

theorem norm_entry_le (B : Op W q) (i j : Word W q) : ‖B i j‖ ≤ ‖B‖ := by
  have h := l2_opNorm_mulVec B (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have h1 := PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (B *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i
  refine le_trans (le_of_eq ?_) h1
  congr 1
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]

/-- **The vacuum expectation of a word sum is a local computation**, up to the words with more than `N` letters. -/
theorem NearWords.exists_localSum {N ρ' m N' : ℕ} {A' : ℝ} (hgrid : GridBound 𝒳 pos q ρ A N ρ' A' m N')
    (hΛ : 1 < Λ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) {f : 𝒳.Cfg → Op W q} (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) :
    ∃ (n : ℕ) (g : 𝒳.Cfg → ℂ), (n : ℝ) ≤ M * (1 / μ) ^ N ∧ LocalSum 𝒳 ρ' A' P (n * m) N' g ∧
      ∀ x, ‖f x 0 0 - g x‖ ≤ δ + P * (1 / Λ) ^ (N + 1) := by
  obtain ⟨f₀, h1, h2⟩ := h
  obtain ⟨n, c, w, hn, hw, hc, hf⟩ := h1.exists_truncation hΛ hμ hμ1 N
  have h3 := LocalSum.sum (fun i => hgrid (w i) (hw i)) hc zero_le_one
  rw [mul_one] at h3
  refine ⟨n, _, hn, h3, fun x => ?_⟩
  have h4 : ∑ i, c i * Letter.prod (w i) x 0 0 = (∑ i, c i • Letter.prod (w i) x) 0 0 := by
    rw [Matrix.sum_apply]; rfl
  rw [h4]
  have h5 : f x 0 0 - (∑ i, c i • Letter.prod (w i) x) 0 0 =
      (f x - f₀ x) 0 0 + (f₀ x - ∑ i, c i • Letter.prod (w i) x) 0 0 := by
    rw [Matrix.sub_apply, Matrix.sub_apply]; ring
  rw [h5]
  exact (norm_add_le _ _).trans (add_le_add ((norm_entry_le _ _ _).trans (h2 x))
    ((norm_entry_le _ _ _).trans (hf x)))

/-- One factor `1 + F`. -/
theorem NearWords.one_add {f : 𝒳.Cfg → Op W q} (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) :
    NearWords 𝒳 pos ρ A Λ μ (1 + P) (1 + M) δ fun x => 1 + f x := by
  simpa using (Words.one.near).add h

/-- Products, with a separate bound for the norm of the second factor. -/
theorem NearWords.mul_of_norm_le {P' M' δ' G : ℝ} (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) {f g : 𝒳.Cfg → Op W q}
    (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (h' : NearWords 𝒳 pos ρ A Λ μ P' M' δ' g) (hg : ∀ x, ‖g x‖ ≤ G) :
    NearWords 𝒳 pos ρ A Λ μ (P * P') (M * M') (P * δ' + δ * G) fun x => f x * g x := by
  obtain ⟨f₀, h1, h2⟩ := h
  obtain ⟨g₀, h1', h2'⟩ := h'
  refine ⟨_, h1.mul (zero_le_one.trans hΛ) hμ h1', fun x => ?_⟩
  have e : f x * g x - f₀ x * g₀ x = f₀ x * (g x - g₀ x) + (f x - f₀ x) * g x := by noncomm_ring
  have hP := h1.norm_le hΛ x
  have hδ := h2 x
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul hP (h2' x) (norm_nonneg _) ((norm_nonneg _).trans hP))
  · exact (norm_mul_le _ _).trans (mul_le_mul hδ (hg x) (norm_nonneg _) ((norm_nonneg _).trans hδ))

theorem NearWords.norm_le (hΛ : 1 ≤ Λ) {f : 𝒳.Cfg → Op W q} (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) (x : 𝒳.Cfg) :
    ‖f x‖ ≤ P + δ := by
  obtain ⟨f₀, h1, h2⟩ := h
  have e : f x = f₀ x + (f x - f₀ x) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h1.norm_le hΛ x) (h2 x))

/-- **An ordered product of factors near one.** With `n` factors and small word sums the weights stay below two,
and the errors add up. -/
theorem NearWords.factors (hΛ : 1 ≤ Λ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) {ι : Type*} (F : ι → 𝒳.Cfg → Op W q) (l : List ι)
    (h : ∀ i ∈ l, NearWords 𝒳 pos ρ A Λ μ P M δ (F i)) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hP : l.length * (P + δ) ≤ 1 / 2)
    (hM : l.length * M ≤ 1 / 2) :
    NearWords 𝒳 pos ρ A Λ μ 2 2 (4 * l.length * δ) fun x => (l.map fun i => 1 + F i x).prod := by
  have hexp : ∀ {t : ℝ}, 0 ≤ t → (l.length : ℝ) * t ≤ 1 / 2 → (1 + t) ^ l.length ≤ 2 := fun {t} ht h1 => by
    have h2 : (1 + t) ^ l.length ≤ Real.exp (l.length * t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
    refine h2.trans ((Real.exp_le_exp.mpr h1).trans ?_)
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hP2 : (l.length : ℝ) * P ≤ 1 / 2 := le_trans (by gcongr; linarith) hP
  -- the exact weights and errors
  have key : ∀ l' : List ι, (∀ i ∈ l', i ∈ l) → l'.length ≤ l.length →
      (∀ x, ‖(l'.map fun i => 1 + F i x).prod‖ ≤ (1 + (P + δ)) ^ l'.length) ∧
      NearWords 𝒳 pos ρ A Λ μ ((1 + P) ^ l'.length) ((1 + M) ^ l'.length)
        (2 * l'.length * (1 + P) ^ l'.length * δ) (fun x => (l'.map fun i => 1 + F i x).prod) := by
    intro l'
    induction l' with
    | nil => exact fun _ _ => ⟨fun x => by simp, by simpa using (Words.one.near)⟩
    | cons i l' ih =>
      intro h1 h2
      rw [List.length_cons] at h2
      obtain ⟨h3, h4⟩ := ih (fun j hj => h1 j (List.mem_cons_of_mem i hj)) (by omega)
      have h5 := h i (h1 i List.mem_cons_self)
      have hle : (1 + (P + δ)) ^ l'.length ≤ 2 :=
        (pow_le_pow_right₀ (by linarith) (by omega)).trans (hexp (by linarith) hP)
      refine ⟨fun x => ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (h3 x) (norm_nonneg _) (by linarith))
        exact (norm_add_le _ _).trans (add_le_add norm_one.le (h5.norm_le hΛ x))
      · have h6 := h5.one_add.mul_of_norm_le hΛ hμ h4 fun x => (h3 x).trans hle
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        refine h6.mono (by rw [pow_succ']) (by rw [pow_succ']) ?_
        have h7 : (1 : ℝ) ≤ (1 + P) ^ (l'.length + 1) := one_le_pow₀ (by linarith)
        push_cast
        rw [pow_succ'] at h7 ⊢
        nlinarith [mul_nonneg hδ (sub_nonneg.mpr h7)]
  refine (key l (fun _ h => h) le_rfl).2.mono (hexp hP0 hP2) (hexp hM0 hM) ?_
  have h8 := hexp hP0 hP2
  have h9 : 0 ≤ (l.length : ℝ) * δ := by positivity
  nlinarith

end Words

/-! ### Quotients -/

/-- The error of a quotient whose denominator is at least one half. -/
theorem abs_div_sub_le {a b a' b' K ε : ℝ} (hb : 1 / 2 ≤ b) (hK : |a| ≤ K * b) (hK1 : 1 ≤ K) (hε : ε ≤ 1 / 4)
    (ha' : |a - a'| ≤ ε) (hb' : |b - b'| ≤ ε) : 1 / 4 ≤ b' ∧ |a / b - a' / b'| ≤ 8 * K * ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp hb'
  have hb4 : 1 / 4 ≤ b' := by linarith
  have hb0 : 0 < b := by linarith
  have hb0' : 0 < b' := by linarith
  refine ⟨hb4, ?_⟩
  have e : a / b - a' / b' = ((a - a') - (a / b) * (b - b')) / b' := by field_simp; ring
  have hr : |a / b| ≤ K := by rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]; exact hK
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans ha'
  rw [e, abs_div, abs_of_pos hb0', div_le_iff₀ hb0']
  calc |a - a' - a / b * (b - b')| ≤ |a - a'| + |a / b| * |b - b'| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ε + K * ε := add_le_add ha' (mul_le_mul hr hb' (abs_nonneg _) (by linarith))
    _ ≤ 2 * K * ε := by nlinarith
    _ ≤ 8 * K * ε * b' := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K) hε0]

end LocalExpectations
