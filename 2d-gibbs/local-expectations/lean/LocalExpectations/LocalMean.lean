import LocalExpectations.WordExpectation
import LocalExpectations.BranchDecay

/-!
# The mean of a local operator is a quotient of two local computations

A branch vector near an operator `O` has the normal form
`v = c • ∏ (1 + F i) * U * ∏ (1 + R j) |0⟩`: the long gates `1 + F i` are close to one and `F i` is a small word sum,
`U` is a product of local unitaries, and the `R j` are small corrections of the short gates (Lemma 9). Conjugation
with `U` maps letters to letters. So
`⟨O⟩_v = ⟨Ψ† (U† O U) Ψ⟩ / ⟨Ψ† Ψ⟩` in the blank word, with `Ψ = ∏ (1 + U† F i U) * ∏ (1 + R j)`, and both
expectations are vacuum expectations of word sums with bounded weights.

* `NearWords.conj`: conjugation of word sums.
* `exists_unnormalized`: the result. For all operators in one vector the means, multiplied with one positive
  function, are local computations.
* `quotient_of_unnormalized`: so a quotient of two means is a quotient of two local computations.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W] {𝒳 : Bits L} {pos : W → Site L} {q ρ ρ' : ℕ} [NeZero q]
  {A A' Λ μ P M δ : ℝ}

/-- Conjugation with a family of unitary matrices maps letters to letters with larger patches. -/
def ConjLetters (𝒳 : Bits L) (pos : W → Site L) (q ρ : ℕ) (A : ℝ) (ρ' : ℕ) (A' : ℝ) (U : 𝒳.Cfg → Op W q) : Prop :=
  ∀ a : Letter 𝒳 pos q ρ A, ∃ a' : Letter 𝒳 pos q ρ' A', ∀ x, a'.op x = (U x)ᴴ * a.op x * U x

theorem conj_listProd {U : Op W q} (hU : U ∈ unitary (Op W q)) (l : List (Op W q)) :
    Uᴴ * l.prod * U = (l.map fun B => Uᴴ * B * U).prod := by
  have h1 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have h2 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  induction l with
  | nil => simp [h2]
  | cons B l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    calc Uᴴ * (B * l.prod) * U = Uᴴ * B * (1 * (l.prod * U)) := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * B * U * (Uᴴ * l.prod * U) := by rw [← h1]; simp only [Matrix.mul_assoc]

/-- **Conjugation of word sums.** -/
theorem NearWords.conj {U : 𝒳.Cfg → Op W q} (hU : ∀ x, U x ∈ unitary (Op W q))
    (hc : ConjLetters 𝒳 pos q ρ A ρ' A' U) {f : 𝒳.Cfg → Op W q} (h : NearWords 𝒳 pos ρ A Λ μ P M δ f) :
    NearWords 𝒳 pos ρ' A' Λ μ P M δ fun x => (U x)ᴴ * f x * U x := by
  obtain ⟨g, ⟨m, c, w, h1, h2, h3⟩, h4⟩ := h
  choose φ hφ using hc
  refine ⟨fun x => (U x)ᴴ * g x * U x, ⟨m, c, fun i => (w i).map φ, ?_, ?_, fun x => ?_⟩, fun x => ?_⟩
  · simpa only [List.length_map] using h1
  · simpa only [List.length_map] using h2
  · beta_reduce
    rw [h3 x, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Letter.prod, conj_listProd (hU x), Letter.prod, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun a _ => (hφ a x).symm
  · have e : (U x)ᴴ * f x * U x - (U x)ᴴ * g x * U x = (U x)ᴴ * (f x - g x) * U x := by noncomm_ring
    rw [e]
    have h5 : ‖(U x)ᴴ * (f x - g x) * U x‖ = ‖f x - g x‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ (hU x)]
      exact CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU x))
    rw [h5]; exact h4 x

/-- A letter as a word sum. -/
theorem Letter.nearWords (hΛ : 0 ≤ Λ) (a : Letter 𝒳 pos q ρ A) {t : ℝ} (ht : 0 ≤ t) :
    NearWords 𝒳 pos ρ A Λ μ (t * Λ) μ 0 fun x => ((t : ℝ) : ℂ) • a.op x := by
  have h := (Words.letter (Λ := Λ) (μ := μ) ((t : ℝ) : ℂ) a).near
  rwa [Complex.norm_real, Real.norm_of_nonneg ht] at h

/-- The mean in a vector that is an operator applied to the blank word. -/
theorem vecMean_mulVec_blank (Ψ O : Op W q) :
    vecMean (Ψ *ᵥ Pi.single 0 1) O = (Ψᴴ * O * Ψ) 0 0 / (Ψᴴ * Ψ) 0 0 := by
  have h : ∀ B : Op W q, star (Ψ *ᵥ Pi.single 0 1) ⬝ᵥ (B *ᵥ (Ψ *ᵥ Pi.single 0 1)) = (Ψᴴ * B * Ψ) 0 0 := fun B => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp [mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
  rw [vecMean, h O]
  have h1 := h 1
  rw [Matrix.one_mulVec, Matrix.mul_one] at h1
  rw [h1]

/-! ### Preparations -/

/-- Local computations with more terms and larger coefficients. -/
theorem LocalSum.mono {ρ₀ m m' N : ℕ} {A₀ P P' : ℝ} {f : 𝒳.Cfg → ℂ} (hA : 1 ≤ A₀)
    (h : LocalSum 𝒳 ρ₀ A₀ P m N f) (hm : m ≤ m') (hP : P ≤ P') (hP0 : 0 ≤ P') : LocalSum 𝒳 ρ₀ A₀ P' m' N f := by
  obtain ⟨c, F, hc, hf⟩ := h
  let one : ScalarLetter 𝒳 ρ₀ A₀ :=
    { fn := fun _ => 1
      patch := ∅
      diam := fun x hx => absurd hx (notMem_empty x)
      loc := fun _ _ _ => rfl
      norm_le := fun _ => by simp
      digits := fun u => by rw [digitNorm_const, norm_one]; exact hA }
  refine ⟨fun i => if h : i.1 < m then c ⟨i, h⟩ else 0, fun i j => if h : i.1 < m then F ⟨i, h⟩ j else one,
    fun i => ?_, fun x => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact (hc _).trans hP
    · rw [norm_zero]; exact hP0
  · rw [hf x]
    symm
    refine (sum_subset (s₁ := univ.map (Fin.castLEEmb hm)) (subset_univ _) fun i _ hi => ?_).symm.trans ?_
    · have h : ¬ i.1 < m := fun h => hi (mem_map.mpr ⟨⟨i, h⟩, mem_univ _, by ext; rfl⟩)
      beta_reduce
      rw [dif_neg h, zero_mul]
    · rw [sum_map]
      refine sum_congr rfl fun i _ => ?_
      have h : ((Fin.castLEEmb hm) i).1 < m := i.2
      beta_reduce
      rw [dif_pos h]
      congr 1
      exact prod_congr rfl fun j _ => by rw [dif_pos h]; rfl

/-- An ordered product of `k` factors near one is near one. -/
theorem norm_listProd_sub_one_le {t : ℝ} (ht : 0 ≤ t) (l : List (Op W q)) (h : ∀ B ∈ l, ‖B - 1‖ ≤ t) :
    ‖l.prod - 1‖ ≤ (1 + t) ^ l.length - 1 := by
  induction l with
  | nil => simp
  | cons B l ih =>
    have h1 := ih fun B' hB' => h B' (List.mem_cons_of_mem B hB')
    have h2 := h B List.mem_cons_self
    have e : (B :: l).prod - 1 = (B - 1) * (l.prod - 1) + (B - 1) + (l.prod - 1) := by
      rw [List.prod_cons]; noncomm_ring
    rw [e, List.length_cons, pow_succ]
    have h3 := (norm_mul_le (B - 1) (l.prod - 1)).trans (mul_le_mul h2 h1 (norm_nonneg _) ht)
    have h4 := norm_add₃_le (a := (B - 1) * (l.prod - 1)) (b := B - 1) (c := l.prod - 1)
    nlinarith

theorem blank_entry (Ψ B : Op W q) : (Ψᴴ * B * Ψ) 0 0 =
    star (Ψ *ᵥ Pi.single 0 1) ⬝ᵥ (B *ᵥ (Ψ *ᵥ Pi.single 0 1)) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]

theorem norm_vecMean_num_le (Ψ O : Op W q) : ‖(Ψᴴ * O * Ψ) 0 0‖ ≤ ‖O‖ * ((Ψᴴ * Ψ) 0 0).re := by
  have h1 := blank_entry Ψ 1
  rw [Matrix.mul_one, Matrix.one_mulVec, star_dotProduct_self] at h1
  rw [blank_entry, h1, Complex.ofReal_re]
  refine (abs_inner_le _ _).trans ?_
  calc _ ≤ vnorm (Ψ *ᵥ Pi.single 0 1) * (‖O‖ * vnorm (Ψ *ᵥ Pi.single 0 1)) :=
        mul_le_mul_of_nonneg_left (vnorm_mulVec_le _ _) (vnorm_nonneg _)
    _ = _ := by ring

theorem gram_entry (Ψ : Op W q) : (Ψᴴ * Ψ) 0 0 = (((Ψᴴ * Ψ) 0 0).re : ℂ) ∧ ‖Ψ 0 0‖ ^ 2 ≤ ((Ψᴴ * Ψ) 0 0).re := by
  have h : (Ψᴴ * Ψ) 0 0 = ((∑ i, ‖Ψ i 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  rw [h, Complex.ofReal_re]
  exact ⟨rfl, single_le_sum (f := fun i => ‖Ψ i 0‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ 0)⟩

/-! ### The two vacuum expectations -/

/-- **Unnormalized means as local computations.** The vector is `c • ∏ (1 + F i) * U * ∏ (1 + G j) |0⟩`, all `F i`
and all `G j` are word sums with small weights `P`, `M` and errors `δ`, and their number is at most `n`. There is
one positive function `D` such that for every operator `O` given by a word sum, `⟨O⟩ D` is a local computation up
to a small error. For `O = 1` this is `D` itself. -/
theorem exists_unnormalized {n N ρg m N' : ℕ} {Ag : ℝ} (hgrid : GridBound 𝒳 pos q ρ' A' N ρg Ag m N') (hAg : 1 ≤ Ag)
    (hΛ : 1 < Λ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hP0 : 0 ≤ P) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : n * (P + δ) ≤ 1 / 8) (hM : n * M ≤ 1 / 2)
    {U : 𝒳.Cfg → Op W q} (hU : ∀ x, U x ∈ unitary (Op W q)) (hc : ConjLetters 𝒳 pos q ρ A ρ' A' U)
    (F G : List (𝒳.Cfg → Op W q)) (hn : F.length + G.length ≤ n)
    (hF : ∀ f ∈ F, NearWords 𝒳 pos ρ A Λ μ P M δ f) (hG : ∀ g ∈ G, NearWords 𝒳 pos ρ' A' Λ μ P M δ g)
    {v : 𝒳.Cfg → Word W q → ℂ}
    (hv : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ v x = c • (((F.map fun f => 1 + f x).prod * U x * (G.map fun g => 1 + g x).prod) *ᵥ
      Pi.single 0 1)) :
    ∃ D : 𝒳.Cfg → ℝ, (∀ x, 1 / 2 ≤ D x ∧ D x ≤ 4) ∧ ∀ {K₁ K₂ : ℝ}, 1 ≤ K₁ → 1 ≤ K₂ → ∀ {O : 𝒳.Cfg → Op W q},
      NearWords 𝒳 pos ρ A Λ μ K₁ K₂ 0 O → (∀ x, ‖O x‖ ≤ 1) → ∃ (k : ℕ) (g : 𝒳.Cfg → ℂ),
        (k : ℝ) ≤ 4 * K₂ * (1 / μ) ^ N ∧ LocalSum 𝒳 ρg Ag (4 * K₁) (k * m) N' g ∧
          ∀ x, ‖vecMean (v x) (O x) * (D x : ℂ) - g x‖ ≤ 16 * K₁ * (n * δ + (1 / Λ) ^ (N + 1)) := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the factors after the conjugation
  set l : List (𝒳.Cfg → Op W q) := (F.map fun f x => (U x)ᴴ * f x * U x) ++ G with hl
  have hlen : (l.length : ℝ) ≤ n := by
    rw [hl, List.length_append, List.length_map]; exact_mod_cast hn
  have hlw : ∀ f ∈ l, NearWords 𝒳 pos ρ' A' Λ μ P M δ f := fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      exact (hF f' hf').conj hU hc
    · exact hG f hf
  have hPδ : 0 ≤ P + δ := by linarith
  have hw := NearWords.factors (F := fun f : 𝒳.Cfg → Op W q => f) hΛ1 hμ.le hδ l hlw hP0 hM0
    ((mul_le_mul_of_nonneg_right hlen hPδ).trans (hP.trans (by norm_num)))
    ((mul_le_mul_of_nonneg_right hlen hM0).trans hM)
  set Ψ : 𝒳.Cfg → Op W q := fun x => (l.map fun f => 1 + f x).prod with hΨ
  have hwΨ : NearWords 𝒳 pos ρ' A' Λ μ 2 2 (4 * n * δ) Ψ :=
    hw.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right (by linarith) hδ)
  -- the product is close to one
  have hΨ1 : ∀ x, ‖Ψ x - 1‖ ≤ 1 / 4 := fun x => by
    have h1 := norm_listProd_sub_one_le hPδ (l.map fun f => 1 + f x) fun B hB => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hB
      rw [add_sub_cancel_left]
      exact (hlw f hf).norm_le hΛ1 x
    refine h1.trans ?_
    rw [List.length_map]
    have h2 : (1 + (P + δ)) ^ l.length ≤ Real.exp (1 / 8) := by
      have h5 : 1 + (P + δ) ≤ Real.exp (P + δ) := by linarith [Real.add_one_le_exp (P + δ)]
      refine (pow_le_pow_left₀ (by linarith) h5 _).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlen hPδ).trans hP)
    have h3 : Real.exp (1 / 8) ≤ 5 / 4 := by
      have h4 := Real.exp_bound' (x := 1 / 8) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      refine h4.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hΨ2 : ∀ x, ‖Ψ x‖ ≤ 2 := fun x => by
    have h1 : Ψ x = 1 + (Ψ x - 1) := by abel
    rw [h1]
    exact (norm_add_le _ _).trans (by have := hΨ1 x; have := norm_one (α := Op W q); linarith)
  have hD : ∀ x, 1 / 2 ≤ (((Ψ x)ᴴ * Ψ x) 0 0).re := fun x => by
    refine le_trans ?_ (gram_entry (Ψ x)).2
    have h1 := (norm_entry_le (Ψ x - 1) 0 0).trans (hΨ1 x)
    have h2 : (1 : ℝ) - 1 / 4 ≤ ‖Ψ x 0 0‖ := by
      have h3 : (1 : ℂ) = Ψ x 0 0 - (Ψ x - 1) 0 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply_eq]; ring
      have h4 := norm_sub_le (Ψ x 0 0) ((Ψ x - 1) 0 0)
      rw [← h3, norm_one] at h4
      linarith
    nlinarith
  -- the mean
  have hmean : ∀ (O : 𝒳.Cfg → Op W q) x, vecMean (v x) (O x) =
      ((Ψ x)ᴴ * ((U x)ᴴ * O x * U x) * Ψ x) 0 0 / ((Ψ x)ᴴ * Ψ x) 0 0 := fun O x => by
    obtain ⟨c, hc0, hvx⟩ := hv x
    have hU1 : U x * (U x)ᴴ = 1 := Unitary.mul_star_self_of_mem (hU x)
    have hU2 : (U x)ᴴ * U x = 1 := Unitary.star_mul_self_of_mem (hU x)
    have e1 : (F.map fun f => 1 + f x).prod * U x * (G.map fun g => 1 + g x).prod = U x * Ψ x := by
      have h1 : (F.map fun f => 1 + f x).prod * U x =
          U x * ((F.map fun f x => (U x)ᴴ * f x * U x).map fun f => 1 + f x).prod := by
        have h2 := conj_listProd (hU x) (F.map fun f => 1 + f x)
        have h3 : ((F.map fun f => 1 + f x).map fun B => (U x)ᴴ * B * U x) =
            (F.map fun f x => (U x)ᴴ * f x * U x).map fun f => 1 + f x := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun f _ => ?_
          change (U x)ᴴ * (1 + f x) * U x = 1 + (U x)ᴴ * f x * U x
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU2]
        rw [← h3, ← h2]
        simp only [← Matrix.mul_assoc]
        rw [hU1, Matrix.one_mul]
      rw [h1, Matrix.mul_assoc, hΨ, hl]
      beta_reduce
      rw [List.map_append, List.prod_append]
    rw [hvx, e1, vecMean_smul hc0, vecMean_mulVec_blank]
    have e2 : (U x * Ψ x)ᴴ * O x * (U x * Ψ x) = (Ψ x)ᴴ * ((U x)ᴴ * O x * U x) * Ψ x := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have e3 : (U x * Ψ x)ᴴ * (U x * Ψ x) = (Ψ x)ᴴ * Ψ x := by
      rw [conjTranspose_mul]
      calc (Ψ x)ᴴ * (U x)ᴴ * (U x * Ψ x) = (Ψ x)ᴴ * ((U x)ᴴ * U x) * Ψ x := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.mul_one]
    rw [e2, e3]
  have hD4 : ∀ x, (((Ψ x)ᴴ * Ψ x) 0 0).re ≤ 4 := fun x => by
    have h1 := (Complex.abs_re_le_norm (((Ψ x)ᴴ * Ψ x) 0 0)).trans (norm_entry_le _ _ _)
    have h2 : ‖(Ψ x)ᴴ * Ψ x‖ ≤ 4 := by
      rw [l2_opNorm_conjTranspose_mul_self]
      nlinarith [hΨ2 x, norm_nonneg (Ψ x)]
    exact (le_abs_self _).trans (h1.trans h2)
  refine ⟨fun x => (((Ψ x)ᴴ * Ψ x) 0 0).re, fun x => ⟨hD x, hD4 x⟩, fun {K₁ K₂} hK₁ hK₂ {O} hO hO1 => ?_⟩
  have hO' := hO.conj hU hc
  have hO1' : ∀ x, ‖(U x)ᴴ * O x * U x‖ ≤ 1 := fun x => by
    rw [CStarRing.norm_mul_mem_unitary _ (hU x)]
    exact (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hU x))).le.trans (hO1 x)
  have hK₁0 : 0 ≤ K₁ := by linarith
  have hK₂0 : 0 ≤ K₂ := by linarith
  have w1 := hO'.mul_of_norm_le hΛ1 hμ.le hwΨ hΨ2
  have hOΨ : ∀ x, ‖(U x)ᴴ * O x * U x * Ψ x‖ ≤ 2 := fun x =>
    (norm_mul_le _ _).trans ((mul_le_mul (hO1' x) (hΨ2 x) (norm_nonneg _) zero_le_one).trans (by norm_num))
  have w2 := hwΨ.adj.mul_of_norm_le hΛ1 hμ.le w1 hOΨ
  obtain ⟨k₁, g, hk₁, hg, hg1⟩ := w2.exists_localSum hgrid hΛ hμ hμ1
  have hΛN : 0 ≤ (1 / Λ) ^ (N + 1) := by positivity
  have hnδ : 0 ≤ (n : ℝ) * δ := mul_nonneg hn0 hδ
  refine ⟨k₁, g, hk₁.trans (le_of_eq (by ring)), hg.mono hAg le_rfl (by linarith) (by positivity), fun x => ?_⟩
  have h1 := hg1 x
  beta_reduce at h1
  rw [← Matrix.mul_assoc] at h1
  have h2 : vecMean (v x) (O x) * ((((Ψ x)ᴴ * Ψ x) 0 0).re : ℂ) =
      ((Ψ x)ᴴ * ((U x)ᴴ * O x * U x) * Ψ x) 0 0 := by
    rw [hmean O x, ← (gram_entry (Ψ x)).1, div_mul_cancel₀]
    rw [(gram_entry (Ψ x)).1]
    have := hD x
    exact_mod_cast (by linarith : (((Ψ x)ᴴ * Ψ x) 0 0).re ≠ 0)
  rw [h2]
  refine h1.trans ?_
  nlinarith [mul_nonneg hK₁0 hnδ, mul_nonneg hK₁0 hΛN, mul_nonneg (sub_nonneg.mpr hK₁) hnδ]

/-- Multiplication of a local computation with a number. -/
theorem LocalSum.smul {ρ₀ m N : ℕ} {A₀ P : ℝ} {f : 𝒳.Cfg → ℂ} (h : LocalSum 𝒳 ρ₀ A₀ P m N f) {t : ℝ} (ht : 0 ≤ t) :
    LocalSum 𝒳 ρ₀ A₀ (t * P) m N fun x => (t : ℂ) * f x := by
  obtain ⟨c, F, hc, hf⟩ := h
  refine ⟨fun i => (t : ℂ) * c i, F, fun i => ?_, fun x => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hc i) ht
  · beta_reduce
    rw [hf x, mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- **A quotient of two means** in one vector, from local computations of the unnormalized means. The second mean
is a positive number of at least `κ`, and it bounds the first one. -/
theorem quotient_of_unnormalized {a b g h : ℂ} {D κ ε : ℝ} (hD : 1 / 2 ≤ D) (hκ : 0 < κ) (hb : b = (b.re : ℂ))
    (hκb : κ ≤ b.re) (hab : ‖a‖ ≤ b.re) (hg : ‖a * D - g‖ ≤ ε) (hh : ‖b * D - h‖ ≤ ε) (hε : 8 * ε ≤ κ) :
    1 / 4 ≤ (((2 / κ : ℝ) : ℂ) * h).re ∧
      ‖a / b - ((2 / κ : ℝ) : ℂ) * g / ((((2 / κ : ℝ) : ℂ) * h).re : ℂ)‖ ≤ 8 * ε / κ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hg
  have hb0 : 0 < b.re := hκ.trans_le hκb
  have hD0 : 0 < D := by linarith
  have h1 : |b.re * D - h.re| ≤ ε := by
    have h2 := (Complex.abs_re_le_norm (b * D - h)).trans hh
    rw [Complex.sub_re] at h2
    have h3 : (b * (D : ℂ)).re = b.re * D := by rw [hb, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    rwa [h3] at h2
  have hbD : b.re / 2 ≤ b.re * D := by nlinarith
  have h4 : 3 / 8 * b.re ≤ h.re := by linarith [(abs_le.mp h1).2]
  have hh0 : 0 < h.re := by nlinarith
  have h5 : (((2 / κ : ℝ) : ℂ) * h).re = 2 / κ * h.re := by rw [Complex.re_ofReal_mul]
  have hκ' : (0 : ℝ) < 2 / κ := by positivity
  refine ⟨?_, ?_⟩
  · rw [h5]
    calc (1 / 4 : ℝ) ≤ 2 / κ * (3 / 8 * κ) := by field_simp; norm_num
      _ ≤ 2 / κ * h.re := mul_le_mul_of_nonneg_left (by linarith) hκ'.le
  · rw [h5]
    have e1 : ((2 / κ : ℝ) : ℂ) * g / ((2 / κ * h.re : ℝ) : ℂ) = g / (h.re : ℂ) := by
      rw [Complex.ofReal_mul, mul_div_mul_left]
      exact_mod_cast hκ'.ne'
    rw [e1, hb]
    have hb' : ((b.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    have hh' : ((h.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
    have e2 : a / (b.re : ℂ) - g / (h.re : ℂ) =
        ((a * D - g) - a / (b.re : ℂ) * ((b.re : ℂ) * D - (h.re : ℂ))) / (h.re : ℂ) := by
      field_simp; ring
    rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg hh0.le, div_le_iff₀ hh0]
    have h6 : ‖a / (b.re : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb0.le, div_le_one hb0]; exact hab
    have h7 : ‖(b.re : ℂ) * D - (h.re : ℂ)‖ ≤ ε := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]; exact h1
    calc _ ≤ ‖a * D - g‖ + ‖a / (b.re : ℂ) * ((b.re : ℂ) * D - (h.re : ℂ))‖ := norm_sub_le _ _
      _ ≤ ε + 1 * ε := by
          rw [norm_mul]
          exact add_le_add hg (mul_le_mul h6 h7 (norm_nonneg _) zero_le_one)
      _ ≤ 8 * ε / κ * (3 / 8 * κ) := by field_simp; nlinarith
      _ ≤ 8 * ε / κ * h.re := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end LocalExpectations
