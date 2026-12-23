import GibbsDepth.PatchVisitDefs
import GibbsDepth.KeyPreparation

/-!
# The exact average of one visit (Lemma 27 and Section 18.5, circuit version)

In one visit of the change of scale the old product `G` acts on the old code. This has to be an exact
positive combination, over new letters `a'`, new shifts `s'` and characters `k` of the old seed, of the new
product `G'` acting on new codes, each followed by its own correction `B W`. This file contains the parts of
the combination, for the columns `PatchVisit.charCol` and the coordinates of `GradedTransport`.

**The weights.** The transported inputs `Ω z` of the new labels `z` have the coordinates `C z w` in the basis
of the old labels `w`. `ProductLaws.product_laws` gives weights `g a' ≥ 0` such that the inputs `Ω z`, with
the weights `∑ g a' plaw a' z`, add up to the product of the new centers. It is applied on the whole region,
although the storage sites `U` have no labels: there the inputs `1/q + σ' H_z` are used in place of `1/q`. The
test `labelTest` of the old labels sees only the trace at these sites, so it does not notice the difference.
It gives `∑ g a' plaw a' z C z w = 1` for every `w`, since `C` does not depend on the old labels at `U`.

**The characters.** The cross terms between different old seeds cancel in the mean over the characters.

**Main results**
* `exists_weights`: the weights, from the clauses (b), (c), (c'), (c'') of `GradedTransportStatement`.
* `sum_charCol`: the mean over the characters, for complex amplitudes.
* `conj_codeDensity_eq_sum`: the exact combination, if the weighted squares of the amplitudes add up to one.
* `exists_exact_average`: both together, with the hypotheses and the final formula of
  `CircuitVisits.PatchVisitStatement`. The factorizations through `B W` are a hypothesis here.
* `nextCenter_posSemidef`: the new centers are positive, since they are close to noisy letters.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace VisitAverage
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport CircuitVisits PatchVisit QuantumCode

/-! ### The test of the old labels -/

section Test
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I U : Finset V} {m : ℕ}
  {v : V → Fin q} {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {w w' : I → Fin q × Fin q}
  {a₀ : I → Fin q × Fin q}

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem newOne_one (x : V) (z : Fin q × Fin q) : newOne v τ' σ' x z 1 = τ' x + (σ' : ℂ) • simplex z := by
  rw [newOne, one_pow, one_pow, one_smul, one_mul, add_sub_cancel]

omit [Fintype V] [DecidableEq V] [NeZero q] in
theorem oldOne_one (x : V) (z : Fin q × Fin q) : oldOne v c₀ σ x z 1 = c₀ x + (σ : ℂ) • simplex z := by
  rw [oldOne, one_pow, one_smul]
  abel

/-- The centers `τ`, with the maximally mixed state at the storage sites. -/
def stored (U : Finset V) (τ : V → Matrix (Fin q) (Fin q) ℂ) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if x ∈ U then (q : ℂ)⁻¹ • 1 else τ x

/-- The maximally mixed state has trace one. -/
theorem trace_mixed (q : ℕ) [NeZero q] : trace ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

/-- **The test of the old labels `w`**: the dual functionals of the old basis off the storage sites, and the
trace at all other sites. -/
def labelTest (U I : Finset V) (c₀ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (w : I → Fin q × Fin q) (x : V) :
    Matrix (Fin q) (Fin q) ℂ :=
  if h : x ∈ I ∧ x ∉ U then dualMat (c₀ x) σ (w ⟨x, h.1⟩) else 1

omit [Fintype V] [NeZero q] in
theorem trace_labelTest_mul {x : V} (h : x ∈ I) (h' : x ∉ U) (M : Matrix (Fin q) (Fin q) ℂ) :
    trace (labelTest U I c₀ σ w x * M) = coord (c₀ x) σ (w ⟨x, h⟩) M := by
  rw [labelTest, dif_pos ⟨h, h'⟩, trace_dualMat_mul]

omit [Fintype V] [NeZero q] in
theorem labelTest_of_mem {x : V} (h : x ∈ U) : labelTest U I c₀ σ w x = 1 := dif_neg fun h' => h'.2 h

omit [Fintype V] [NeZero q] in
theorem labelTest_of_notMem {x : V} (h : x ∉ I) : labelTest U I c₀ σ w x = 1 := dif_neg fun h' => h h'.1

/-- The test sees only the trace of an input at the storage sites. -/
theorem trace_labelTest_congr {S : Finset V} {W : Op V q} (hW : SupportedOn S W)
    {ξ ξ' : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x ∈ I, x ∉ U → ξ x = ξ' x)
    (h' : ∀ x ∈ I, x ∈ U → trace (ξ x) = trace (ξ' x)) :
    trace (productOp (labelTest U I c₀ σ w) * (W * prodDens (I \ S) ξ)) =
      trace (productOp (labelTest U I c₀ σ w) * (W * prodDens (I \ S) ξ')) := by
  have key (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
      trace (productOp (labelTest U I c₀ σ w) * (W * prodDens (I \ S) ξ)) =
        trace (productOp (fun x => (if x ∈ I \ S then ξ x else 1) * labelTest U I c₀ σ w x) * W) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, prodDens, productOp_mul]
  rw [key, key]
  refine trace_productOp_mul_congr hW (fun x hx => ?_) fun x hx => ?_
  · have hx' : x ∉ I \ S := fun h => (mem_sdiff.mp h).2 hx
    rw [if_neg hx', if_neg hx']
  · by_cases hI : x ∈ I
    · have hx' : x ∈ I \ S := mem_sdiff.mpr ⟨hI, hx⟩
      rw [if_pos hx', if_pos hx']
      by_cases hU : x ∈ U
      · rw [labelTest_of_mem hU, Matrix.mul_one, Matrix.mul_one, h' x hI hU]
      · rw [h x hI hU]
    · have hx' : x ∉ I \ S := fun h => hI (mem_sdiff.mp h).1
      rw [if_neg hx', if_neg hx']

/-- `trace_labelTest_congr` for an input on the whole region. -/
theorem trace_labelTest_congr' {ξ ξ' : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x ∈ I, x ∉ U → ξ x = ξ' x)
    (h' : ∀ x ∈ I, x ∈ U → trace (ξ x) = trace (ξ' x)) :
    trace (productOp (labelTest U I c₀ σ w) * prodDens I ξ) =
      trace (productOp (labelTest U I c₀ σ w) * prodDens I ξ') := by
  have h1 := trace_labelTest_congr (c₀ := c₀) (σ := σ) (w := w) (SupportedOn.one (∅ : Finset V)) h h'
  rwa [sdiff_empty, Matrix.one_mul, Matrix.one_mul] at h1

/-- The test of the labels `w` vanishes on the old basis at other labels. -/
theorem trace_labelTest_old (hc₀ : ∀ x ∈ I, x ∉ U → trace (c₀ x) = 1) (hσ : σ ≠ 0) {x : I} (hx : (x : V) ∉ U)
    (hw : w x ≠ w' x) :
    trace (productOp (labelTest U I c₀ σ w) * gdens U I (oldOne v c₀ σ) w' 1) = 0 := by
  rw [gdens, trace_productOp_mul_prodDens]
  refine prod_eq_zero (mem_univ (x : V)) ?_
  rw [if_pos x.2, trace_labelTest_mul x.2 hx, gsite, if_neg hx, dif_pos x.2, oldOne_one,
    coord_input (hc₀ x x.2 hx) hσ, if_neg hw]

/-- The mean of the old basis under the law of the labels is the product of the new centers. -/
theorem sum_plaw_gdens (hτ' : ∀ x : I, (x : V) ∉ U → τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) :
    ∑ w, (plaw q m a₀ w : ℂ) • gdens U I (oldOne v c₀ σ) w 1 = prodDens I (stored U τ') := by
  ext i j
  let F (x : I) (b : Fin q × Fin q) : ℂ :=
    (if (x : V) ∈ U then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else c₀ x + (σ : ℂ) • simplex b)
      (i x) (j x)
  have h1 (w : I → Fin q × Fin q) : ((plaw q m a₀ w : ℂ) • gdens U I (oldOne v c₀ σ) w 1) i j =
      if AgreeOff I i j then ∏ x : I, ((labelLaw q m (a₀ x) (w x) : ℂ) * F x (w x)) else 0 := by
    rw [Matrix.smul_apply, gdens, prodDens_apply, smul_eq_mul, mul_ite, mul_zero, ← prod_coe_sort I,
      prod_mul_distrib, plaw, Complex.ofReal_prod]
    refine if_congr Iff.rfl (congrArg _ (prod_congr rfl fun x _ => ?_)) rfl
    simp only [F, gsite, dif_pos x.2, oldOne_one]
  rw [Matrix.sum_apply, sum_congr rfl fun w _ => h1 w, prodDens_apply]
  split_ifs with h
  · rw [← Fintype.prod_sum fun (x : I) b => (labelLaw q m (a₀ x) b : ℂ) * F x b, ← prod_coe_sort I]
    refine prod_congr rfl fun x _ => ?_
    by_cases hx : (x : V) ∈ U
    · have h2 : ∑ b, (labelLaw q m (a₀ x) b : ℂ) = 1 := by exact_mod_cast sum_labelLaw (m := m) (a₀ x)
      simp only [F, stored, if_pos hx]
      rw [← sum_mul, h2, one_mul]
    · simp only [F, stored, if_neg hx]
      rw [hτ' x hx, nextCenter, Matrix.sum_apply]
      exact sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul]
  · exact sum_const_zero

/-- The test of any labels is not zero on the product of the new centers. -/
theorem trace_labelTest_centers_ne_zero (hc₀ : ∀ x ∈ I, x ∉ U → trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, (x : V) ∉ U → τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) :
    trace (productOp (labelTest U I c₀ σ w) * prodDens I (stored U τ')) ≠ 0 := by
  rw [trace_productOp_mul_prodDens]
  refine prod_ne_zero_iff.mpr fun x _ => ?_
  by_cases hI : x ∈ I
  · rw [if_pos hI]
    by_cases hU : x ∈ U
    · rw [labelTest_of_mem hU, Matrix.one_mul, stored, if_pos hU, trace_mixed]
      exact one_ne_zero
    · rw [trace_labelTest_mul hI hU, stored, if_neg hU, hτ' ⟨x, hI⟩ hU, nextCenter, map_sum]
      simp only [map_smul, coord_input (hc₀ x hI hU) hσ, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, if_pos (mem_univ _)]
      exact Complex.ofReal_ne_zero.mpr (labelLaw_pos _ _).ne'
  · rw [if_neg hI, labelTest_of_notMem hI, trace_one, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne q)

/-- The test does not see labels at the storage sites: there the new inputs of `product_laws` may have the
labels `1/q + σ' H_z`, while the new inputs of the visit have none. -/
theorem trace_labelTest_new (htr : ∀ x ∈ I, trace (stored U τ' x) = 1) (z : I → Fin q × Fin q) {𝒜 : Type*}
    [Fintype 𝒜] {Sα : 𝒜 → Finset V} {W : 𝒜 → Op V q} (hW : ∀ α, SupportedOn (Sα α) (W α)) :
    trace (productOp (labelTest U I c₀ σ w) * (prodDens I (siteInput (stored U τ') σ' I z) +
        ∑ α, W α * prodDens (I \ Sα α) (siteInput (stored U τ') σ' I z))) =
      trace (productOp (labelTest U I c₀ σ w) * (gdens U I (newOne v τ' σ') z 1 +
        ∑ α, W α * prodDens (I \ Sα α) (gsite U I (newOne v τ' σ') z 1))) := by
  have e₁ : ∀ x ∈ I, x ∉ U → siteInput (stored U τ') σ' I z x = gsite U I (newOne v τ' σ') z 1 x :=
    fun x hx hxU => by
      rw [siteInput_of_mem z hx, stored, if_neg hxU, gsite, if_neg hxU, dif_pos hx, newOne_one]
  have e₂ : ∀ x ∈ I, x ∈ U → trace (siteInput (stored U τ') σ' I z x) =
      trace (gsite U I (newOne v τ' σ') z 1 x) := fun x hx hxU => by
    rw [trace_siteInput htr z hx, gsite, if_pos hxU, trace_mixed]
  rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Matrix.mul_sum, Matrix.mul_sum, trace_sum,
    trace_sum, trace_labelTest_congr' e₁ e₂, sum_congr rfl fun α _ => trace_labelTest_congr (hW α) e₁ e₂,
    gdens]

end Test

/-! ### A. The positive weights -/

section Weights
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {I U : Finset V} {m : ℕ}
  {v : V → Fin q} {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {a₀ : I → Fin q × Fin q}

/-- **The weights at `t = 1`**, for real coordinates `C₁` that do not depend on the old labels at the storage
sites. Every old label `w` gets the total weight one. -/
theorem exists_weights_aux (hc₀ : ∀ x ∈ I, x ∉ U → trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, (x : V) ∉ U → τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x)
    (hpos : ∀ x ∈ I, x ∉ U → (τ' x).PosSemidef) (hσ' : 0 < σ') (hσ'1 : σ' ≤ 1)
    (hθ : ((q : ℝ) ^ m)⁻¹ * #I ≤ 1 / 10) {𝒜 : Type*} [Fintype 𝒜] {Sα : 𝒜 → Finset V} {b : 𝒜 → ℝ}
    {W : 𝒜 → (I → Fin q × Fin q) → Op V q} (hS : ∀ α, Sα α ⊆ I)
    (hW : ∀ α z, (W α z).IsHermitian ∧ SupportedOn (Sα α) (W α z) ∧ ‖W α z‖ ≤ b α)
    (hb : ∑ α, (lawConst q / σ') ^ #(Sα α) * b α ≤ 1 / 10)
    {C₁ : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℝ}
    (hC : ∀ z, ∑ w, ((plaw q m a₀ w : ℂ) * (C₁ z w : ℂ)) • gdens U I (oldOne v c₀ σ) w 1 =
      gdens U I (newOne v τ' σ') z 1 + ∑ α, W α z * prodDens (I \ Sα α) (gsite U I (newOne v τ' σ') z 1))
    (hU : ∀ z w w', (∀ x : I, (x : V) ∉ U → w x = w' x) → C₁ z w = C₁ z w') :
    ∃ g : (I → Fin q × Fin q) → ℝ, (∀ a, 0 ≤ g a) ∧
      ∀ w, ∑ a', g a' * ∑ z, plaw q m a' z * C₁ z w = 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  -- the new centers, with the maximally mixed state at the storage sites
  have hdens : ∀ x ∈ I, (stored U τ' x).PosSemidef ∧ trace (stored U τ' x) = 1 := fun x hx => by
    by_cases hxU : x ∈ U
    · rw [stored, if_pos hxU]
      refine ⟨PosSemidef.one.smul ?_, trace_mixed q⟩
      have h1 : (0 : ℂ) ≤ (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
      rwa [Complex.ofReal_inv, Complex.ofReal_natCast] at h1
    · rw [stored, if_neg hxU]
      refine ⟨hpos x hx hxU, ?_⟩
      have h1 : ∑ z, (labelLaw q m (a₀ ⟨x, hx⟩) z : ℂ) = 1 := by
        exact_mod_cast sum_labelLaw (m := m) (a₀ ⟨x, hx⟩)
      rw [hτ' ⟨x, hx⟩ hxU, nextCenter, trace_sum]
      simp only [trace_smul, trace_add, trace_simplex, hc₀ x hx hxU, smul_eq_mul, mul_zero, add_zero, mul_one]
      exact h1
  obtain ⟨g, hg0, -, hg⟩ := product_laws hdens hσ' hσ'1 hS hW hb (θ := ((q : ℝ) ^ m)⁻¹) (by positivity) hθ
  refine ⟨g, hg0, fun w => ?_⟩
  set M : Op V q := productOp (labelTest U I c₀ σ w) with hM
  set κ : ℂ := trace (M * prodDens I (stored U τ')) with hκ
  have hκ0 : κ ≠ 0 := trace_labelTest_centers_ne_zero hc₀ hσ hτ'
  -- the test of the new inputs
  have h1 (z : I → Fin q × Fin q) : trace (M * (prodDens I (siteInput (stored U τ') σ' I z) +
      ∑ α, W α z * prodDens (I \ Sα α) (siteInput (stored U τ') σ' I z))) = C₁ z w * κ := by
    rw [hM, trace_labelTest_new (v := v) (fun x hx => (hdens x hx).2) z fun α => (hW α z).2.1, ← hC z, hκ,
      ← sum_plaw_gdens (v := v) hτ', Matrix.mul_sum, trace_sum, Matrix.mul_sum, trace_sum, mul_sum]
    refine sum_congr rfl fun w' _ => ?_
    rw [Matrix.mul_smul, trace_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    by_cases hw : ∀ x : I, (x : V) ∉ U → w x = w' x
    · rw [hU z w w' hw]; ring
    · push Not at hw
      obtain ⟨x, hx, hne⟩ := hw
      rw [hM, trace_labelTest_old hc₀ hσ hx hne, mul_zero, mul_zero, mul_zero]
  -- the test of the sum
  have h2 : ∑ z, ((∑ a', g a' * plaw q m a' z : ℝ) : ℂ) * (C₁ z w * κ) = κ := by
    refine Eq.trans ?_ (congrArg (fun A => trace (M * A)) hg)
    beta_reduce
    rw [Matrix.mul_sum, trace_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, trace_smul, h1, smul_eq_mul]
    rfl
  have h3 : ((∑ a', g a' * ∑ z, plaw q m a' z * C₁ z w : ℝ) : ℂ) * κ = 1 * κ := by
    rw [one_mul]
    refine Eq.trans ?_ h2
    have h4 : ∑ a', g a' * ∑ z, plaw q m a' z * C₁ z w =
        ∑ z, (∑ a', g a' * plaw q m a' z) * C₁ z w := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun a' _ => by ring
    rw [h4, Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun z _ => by rw [Complex.ofReal_mul, mul_assoc]
  exact_mod_cast mul_right_cancel₀ hκ0 h3

end Weights

/-! ### B, C. The average over the characters and the exact combination -/

section Columns
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (I : Finset V) {S Y : Type*}
  [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]

omit [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] in
/-- **The average over the characters** removes the cross terms between different old seeds. This is
`CircuitVisits.sum_char_vecMulVec` for complex amplitudes. -/
theorem sum_charCol (v : Word (S ⊕ Y) q → Word I q → ℂ) (A : Word S q → Word Y q → ℂ) (y : Word Y q) :
    ∑ k, vecMulVec (charCol I v A k y) (star (charCol I v A k y)) =
      ∑ l, ((‖A l y‖ ^ 2 : ℝ) : ℂ) • vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) := by
  have hN : ((q ^ Fintype.card S : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne q))
  have hc : ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
      star ((√((q ^ Fintype.card S : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    exact HidingCode.inv_sqrt_mul_self _
  ext i j
  have h1 (k : Word S q) : charCol I v A k y i * star (charCol I v A k y j) =
      ((q ^ Fintype.card S : ℕ) : ℂ)⁻¹ * ∑ l, ∑ l', (seedPhase k l * star (seedPhase k l')) *
        ((A l y * v (Sum.elim l y) i) * star (A l' y * v (Sum.elim l' y) j)) := by
    rw [← hc]
    simp only [charCol, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, star_mul', star_sum]
    rw [mul_mul_mul_comm, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => sum_congr rfl fun l' _ => by ring
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, h1]
  rw [← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, sum_eq_single l (fun l' _ hl => by rw [← sum_mul, sum_seedPhase, if_neg hl.symm, zero_mul])
    (by simp), ← sum_mul, sum_seedPhase, if_pos rfl, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have h2 : ((‖A l y‖ ^ 2 : ℝ) : ℂ) = A l y * star (A l y) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [h2, star_mul']
  ring

/-- **The exact combination.** Suppose that the squares of the amplitudes, averaged over the shifts and with
the weights `g` over the letters, are one for every old seed and every message. If the old product `G` maps
the columns with characters to the images of the new code under `B W G'`, for all letters `a`, shifts `s` and
characters `k`, then the old product applied to the old code is the exact combination of all these terms. -/
theorem conj_codeDensity_eq_sum {A Sh : Type*} [Fintype A] [Fintype Sh] (v : Word (S ⊕ Y) q → Word I q → ℂ)
    (u : A → Sh → Word Y q → Word I q → ℂ) (amp : A → Sh → Word S q → Word Y q → ℂ) (g : A → ℝ)
    (hg : ∀ l y, ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, ‖amp a s l y‖ ^ 2) = 1) {G G' : Op V q}
    {B W : A → Sh → Word S q → Op V q}
    (hfac : ∀ a s k, G * cols I (charCol I v (amp a s) k) = B a s k * W a s k * (G' * cols I (u a s)))
    {ω : Op V q} (hω : SupportedOn Iᶜ ω) :
    G * (embed I (codeDensity v) * ω) * Gᴴ = ∑ e : A × Sh × Word S q,
      ((g e.1 / (Fintype.card Sh * Fintype.card (Word S q)) : ℝ) : ℂ) •
        (B e.1 e.2.1 e.2.2 * W e.1 e.2.1 e.2.2 * G' * (embed I (codeDensity (u e.1 e.2.1)) * ω) * G'ᴴ *
          (W e.1 e.2.1 e.2.2)ᴴ * (B e.1 e.2.1 e.2.2)ᴴ) := by
  set Nk := Fintype.card (Word S q) with hNk
  set NY := Fintype.card (Word Y q) with hNY
  let r (a : A) : ℝ := g a / (Fintype.card Sh * Nk)
  let Xf (a : A) (s : Sh) (k : Word S q) : Op I q :=
    ∑ y, vecMulVec (charCol I v (amp a s) k y) (star (charCol I v (amp a s) k y))
  -- the weight of every old vector
  have hw (l : Word S q) (y : Word Y q) : ∑ a, ∑ s, r a * ‖amp a s l y‖ ^ 2 = (Nk : ℝ)⁻¹ := by
    calc ∑ a, ∑ s, r a * ‖amp a s l y‖ ^ 2 =
          (Nk : ℝ)⁻¹ * ∑ a, g a * ((Fintype.card Sh : ℝ)⁻¹ * ∑ s, ‖amp a s l y‖ ^ 2) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [← mul_sum]
          simp only [r]
          rw [div_eq_mul_inv, mul_inv]
          ring
      _ = _ := by rw [hg, mul_one]
  have havg : codeDensity v = ∑ a, ∑ s, ∑ k, (((NY : ℝ)⁻¹ * r a : ℝ) : ℂ) • Xf a s k := by
    have h1 (a : A) (s : Sh) : ∑ k, (((NY : ℝ)⁻¹ * r a : ℝ) : ℂ) • Xf a s k =
        ∑ y, ∑ l, (((NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) : ℝ) : ℂ) •
          vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) := by
      rw [← smul_sum, sum_comm, sum_congr rfl fun y _ => sum_charCol I v (amp a s) y, smul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul, mul_assoc]
    have hcard : (Fintype.card (Word (S ⊕ Y) q) : ℂ) = Nk * NY := by
      rw [hNk, hNY]
      simp only [Fintype.card_fun, Fintype.card_sum, pow_add]
      push_cast
      ring
    rw [codeDensity, KeyPreparation.sum_word, hcard, smul_sum, sum_congr rfl fun a _ =>
      sum_congr rfl fun s _ => h1 a s]
    have h2 : ∑ a, ∑ s, ∑ y, ∑ l, (((NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) : ℝ) : ℂ) •
        vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) =
          ∑ l, ∑ y, ∑ a, ∑ s, (((NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) : ℝ) : ℂ) •
            vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) := by
      calc _ = ∑ a, ∑ y, ∑ l, ∑ s, (((NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) : ℝ) : ℂ) •
              vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) :=
            sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun y _ => sum_comm)
        _ = ∑ y, ∑ l, ∑ a, ∑ s, (((NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) : ℝ) : ℂ) •
              vecMulVec (v (Sum.elim l y)) (star (v (Sum.elim l y))) :=
            sum_comm.trans (sum_congr rfl fun y _ => sum_comm)
        _ = _ := sum_comm
    rw [h2]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [← sum_smul]
    congr 1
    have h3 : ∑ a, ∑ s, (NY : ℝ)⁻¹ * (r a * ‖amp a s l y‖ ^ 2) = (NY : ℝ)⁻¹ * (Nk : ℝ)⁻¹ := by
      rw [← hw l y, mul_sum]
      exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    have h4 := congrArg (fun x : ℝ => (x : ℂ)) h3
    simp only [Complex.ofReal_sum] at h4
    rw [h4]
    push_cast
    rw [mul_inv, mul_comm]
  rw [havg, conj_nested]
  conv_rhs => simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => sum_congr rfl fun k _ =>
    conj_term I (hfac a s k) hω (r a)

end Columns

/-! ### The new centers are densities -/

section Centers
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem one_add_posSemidef {H : Matrix (Fin q) (Fin q) ℂ} (hH : H.IsHermitian) (h : ‖H‖ ≤ 1) :
    (1 + H).PosSemidef := by
  have h1 : (1 + H).IsHermitian := isHermitian_one.add hH
  refine h1.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  have h3 := abs_eigenvalue_sub_one_le h1 i
  rw [add_sub_cancel_left] at h3
  have h4 := (abs_le.mp (h3.trans h)).1
  rw [Pi.zero_apply]
  linarith

omit [NeZero q] in
theorem isHermitian_ofReal_smul {A : Matrix (Fin q) (Fin q) ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

omit [NeZero q] in
theorem noisyLetter_isHermitian (δ : ℝ) (w : Fin q) : (noisyLetter δ w).IsHermitian := by
  refine (isHermitian_ofReal_smul ?_ _).add (isHermitian_ofReal_smul isHermitian_one _)
  rw [IsHermitian, conjTranspose_single, star_one]

/-- A Hermitian matrix within `δ / q` of a noisy letter with the noise rate `δ` is positive. -/
theorem posSemidef_of_near_noisyLetter {A : Matrix (Fin q) (Fin q) ℂ} (hA : A.IsHermitian) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {w : Fin q} (h : ‖A - noisyLetter δ w‖ ≤ δ / q) : A.PosSemidef := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : 0 < δ / q := div_pos hδ hq
  have hr0 : ((δ / q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set H : Matrix (Fin q) (Fin q) ℂ := (((δ / q)⁻¹ : ℝ) : ℂ) • (A - noisyLetter δ w) with hH
  have h1 : ‖H‖ ≤ 1 := by
    rw [hH, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr,
      mul_one]
    exact h
  have h2 : A = ((1 - δ : ℝ) : ℂ) • Matrix.single w w 1 + ((δ / q : ℝ) : ℂ) • (1 + H) := by
    rw [smul_add, hH, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul,
      noisyLetter]
    abel
  rw [h2]
  refine PosSemidef.add (PosSemidef.smul ?_ (by exact_mod_cast sub_nonneg.mpr hδ1))
    ((one_add_posSemidef (isHermitian_ofReal_smul (hA.sub (noisyLetter_isHermitian δ w)) _) h1).smul
      (by exact_mod_cast hr.le))
  have h3 : Matrix.single w w (1 : ℂ) = ket (Pi.single w 1) := by
    ext i j
    rw [ket, vecMulVec_apply, Pi.star_apply, single_apply, Pi.single_apply, Pi.single_apply]
    by_cases hi : i = w <;> by_cases hj : j = w
    · simp [hi, hj]
    · simp [hj, Ne.symm hj]
    · simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  rw [h3]
  exact ket_posSemidef _

/-- **The new centers are positive**: they are close to the noisy letters. -/
theorem nextCenter_posSemidef {I : Type*} {m : ℕ} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ : ℝ}
    {a : I → Fin q × Fin q} {x : I} {δ : ℝ} {w : Fin q} (hc : (c₀ x).IsHermitian) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (h : ‖c₀ x - noisyLetter δ w‖ ≤ δ / (64 * q ^ 2)) (hσδ : σ ≤ δ / (64 * q ^ 2)) :
    (nextCenter m c₀ σ a x).PosSemidef := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlaw : ∑ z, (labelLaw q m (a x) z : ℂ) = 1 := by exact_mod_cast sum_labelLaw (m := m) (a x)
  set H : Matrix (Fin q) (Fin q) ℂ := ∑ z, (labelLaw q m (a x) z : ℂ) • simplex z with hH
  have e : nextCenter m c₀ σ a x = c₀ x + (σ : ℂ) • H := by
    rw [nextCenter, hH, smul_sum]
    simp only [smul_add, sum_add_distrib, ← sum_smul, hlaw, one_smul]
    congr 1
    exact sum_congr rfl fun z _ => smul_comm _ _ _
  have hHn : ‖H‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_labelLaw (q := q) (m := m) (a x)]
    refine sum_le_sum fun z _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
    exact mul_le_of_le_one_right (labelLaw_pos _ _).le (norm_simplex_le z)
  have hHh : H.IsHermitian := by
    rw [hH, IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun z _ => isHermitian_ofReal_smul (simplex_isHermitian z) _
  rw [e]
  refine posSemidef_of_near_noisyLetter (w := w) (hc.add (isHermitian_ofReal_smul hHh σ)) hδ hδ1 ?_
  have h1 : c₀ x + (σ : ℂ) • H - noisyLetter δ w = (c₀ x - noisyLetter δ w) + (σ : ℂ) • H := by abel
  have h2 : ‖(σ : ℂ) • H‖ ≤ σ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
    exact mul_le_of_le_one_right hσ hHn
  have h3 : δ / (64 * q ^ 2) + δ / (64 * q ^ 2) ≤ δ / q := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq0 : (0 : ℝ) ≤ q := by linarith
    nlinarith [mul_nonneg hδ.le hq0, mul_nonneg (mul_nonneg hδ.le hq0) (sub_nonneg.mpr hq)]
  rw [h1]
  linarith [norm_add_le (c₀ x - noisyLetter δ w) ((σ : ℂ) • H)]

end Centers

/-! ### The exact average of one visit -/

section Main
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- A polynomial with real coefficients is real at `t = 1`. -/
theorem ofReal_re_evalP {N : ℕ} {A : ℕ → ℂ} (h : ∀ n, star (A n) = A n) :
    (((evalP N A 1).re : ℝ) : ℂ) = evalP N A 1 := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [evalP, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [one_pow, one_smul]
  exact h n

/-- **The weights of a visit**, from the clauses (b), (c), (c'), (c'') of
`GradedTransport.GradedTransportStatement`. -/
theorem exists_weights {X N m : ℕ} {I U : Finset V} {v : V → Fin q} {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ}
    {σ σ' : ℝ} {a₀ : I → Fin q × Fin q} (hc₀ : ∀ x ∈ I, x ∉ U → trace (c₀ x) = 1) (hσ : σ ≠ 0)
    (hτ' : ∀ x : I, (x : V) ∉ U → τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x)
    (hpos : ∀ x ∈ I, x ∉ U → (τ' x).PosSemidef) (hσ' : 0 < σ') (hσ'1 : σ' ≤ 1) (hX : 2 ≤ X)
    (hlaw : lawConst q / σ' ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ))) (hθ : ((q : ℝ) ^ m)⁻¹ * #I ≤ 1 / 10)
    {Ωc : (I → Fin q × Fin q) → ℕ → Op V q} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    {𝒜 : Type*} [Fintype 𝒜] {Sα : 𝒜 → Finset V} {b : 𝒜 → ℝ} {W : 𝒜 → (I → Fin q × Fin q) → Op V q}
    (hS : ∀ α, Sα α ⊆ I ∧ Disjoint (Sα α) U ∧ (#(Sα α) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ 0 ≤ b α)
    (hb : ∑ α, Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(Sα α)) * b α ≤ (X : ℝ) ^ (-10 : ℝ))
    (hW : ∀ z, (∀ α, (W α z).IsHermitian ∧ SupportedOn (Sα α) (W α z) ∧ ‖W α z‖ ≤ b α) ∧
      evalP N (Ωc z) 1 = gdens U I (newOne v τ' σ') z 1 +
        ∑ α, W α z * prodDens (I \ Sα α) (gsite U I (newOne v τ' σ') z 1))
    (hC : ∀ z (t : ℂ), ∑ w, ((plaw q m a₀ w : ℂ) * evalP N (Cc z w) t) • gdens U I (oldOne v c₀ σ) w t =
      evalP N (Ωc z) t)
    (hreal : ∀ z w n, star (Cc z w n) = Cc z w n)
    (hfew : ∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I) (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, (#(Tl i) : ℝ) ≤ n + (X : ℝ) ^ (3 / 4 : ℝ) ∧ (∀ x ∈ Tl i, (x : V) ∉ U) ∧
        ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧ ∀ w, Cc z w n = ∑ i, f i w) :
    ∃ g : (I → Fin q × Fin q) → ℝ, (∀ a, 0 ≤ g a) ∧
      ∀ {S : Type*} [Fintype S] (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (l' : S → ZMod q)
        (w : I → Fin q × Fin q), ∑ a', g a' * ((Fintype.card (I → Fin (m + 2) → ZMod q) : ℝ)⁻¹ *
          ∑ s', (evalP N (Cc (shortLabel Mg a' l' s') w) 1).re) = 1 := by
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h10 : (X : ℝ) ^ (-10 : ℝ) ≤ 1 / 10 := by
    calc (X : ℝ) ^ (-10 : ℝ) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos two_pos hX2 (by norm_num)
      _ = ((2 : ℝ) ^ 10)⁻¹ := by
          rw [Real.rpow_neg zero_le_two, ← Real.rpow_natCast]
          norm_num
      _ ≤ 1 / 10 := by norm_num
  have hb' : ∑ α, (lawConst q / σ') ^ #(Sα α) * b α ≤ 1 / 10 := by
    refine (sum_le_sum fun α _ => mul_le_mul_of_nonneg_right ?_ (hS α).2.2.2).trans (hb.trans h10)
    have h0 : 0 ≤ lawConst q / σ' := by rw [lawConst]; positivity
    rw [mul_comm ((X : ℝ) ^ (1 / 8 : ℝ)), Real.exp_nat_mul]
    exact pow_le_pow_left₀ h0 hlaw _
  obtain ⟨g, hg0, hg⟩ := exists_weights_aux (v := v) (C₁ := fun z w => (evalP N (Cc z w) 1).re) hc₀ hσ hτ'
    hpos hσ' hσ'1 hθ (fun α => (hS α).1) (fun α z => (hW z).1 α) hb' (fun z => by
      rw [← (hW z).2, ← hC z 1]
      exact sum_congr rfl fun w _ => by rw [ofReal_re_evalP (hreal z w)])
    (fun z w w' h => by
      have e : Cc z w = Cc z w' := funext fun n => by
        obtain ⟨ι, _, Tl, f, hf, hCf⟩ := hfew z n
        rw [hCf, hCf]
        exact sum_congr rfl fun i _ => (hf i).2.2 w w' fun x hx => h x ((hf i).2.1 x hx)
      exact congrArg (fun A => (evalP N A 1).re) e)
  refine ⟨g, hg0, fun {S} _ Mg l' w => ?_⟩
  rw [← hg w]
  refine sum_congr rfl fun a' _ => congrArg _ ?_
  have hcard : (Fintype.card (I → Fin (m + 2) → ZMod q) : ℝ) = ((q : ℝ) ^ (m + 2)) ^ Fintype.card I := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  rw [hcard]
  exact average_shortLabel_shift Mg a' l' fun z => (evalP N (Cc z w) 1).re

/-- The bounds on the numbers of a visit, for large `X`. -/
theorem exists_numbers (q : ℕ) (C : ℝ) : ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X m n : ℕ} {σ σ' : ℝ}, X₀ ≤ X →
    (n : ℝ) ≤ C * X ^ 2 → (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → σ ≤ 1 → 0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ →
    Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) → σ' ≤ 1 ∧ ((q : ℝ) ^ m)⁻¹ * n ≤ 1 / 10 ∧
      lawConst q / σ' ≤ Real.exp ((X : ℝ) ^ (1 / 8 : ℝ)) := by
  obtain ⟨X₁, h₁⟩ := Filter.eventually_atTop.mp (eventually_rnums q C 1 (c₁ := 1) one_pos)
  refine ⟨max X₁ 2, le_max_right _ _, fun {X m n σ σ'} hX hn hm hσ hσ' hσσ' hlog => ?_⟩
  have H := h₁ X ((le_max_left _ _).trans hX)
  have hX3 := H.three_le
  have hX0 : (0 : ℝ) < X := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (X : ℝ) ^ (-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h2 := Real.rpow_nonneg hX0.le (-20 : ℝ)
    calc σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ := hσσ'
      _ ≤ (X : ℝ) ^ (-20 : ℝ) * 1 := mul_le_mul_of_nonneg_left hσ h2
      _ ≤ 1 := by rwa [mul_one]
  · have h1 : ((q : ℝ) ^ m)⁻¹ ≤ ((X : ℝ) ^ 3)⁻¹ := inv_anti₀ (by positivity) hm
    refine (mul_le_mul h1 hn (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [show ((X : ℝ) ^ 3)⁻¹ * (C * X ^ 2) = C / X by field_simp, div_le_iff₀ hX0]
    linarith [H.tenC]
  · have h1 : 1 / σ' ≤ Real.exp ((X : ℝ) ^ (1 / 10 : ℝ)) := by
      rw [← Real.exp_log (one_div_pos.mpr hσ')]
      exact Real.exp_le_exp.mpr hlog
    have h2 : (0 : ℝ) ≤ lawConst q := by rw [lawConst]; positivity
    have h3 : (1 : ℝ) ≤ (X : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_trans ?_ H.coeff)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right h2 h3

/-- **The exact average of one visit.** The hypotheses on the numbers and on the centers are those of
`CircuitVisits.PatchVisitStatement`, and `σ ≤ 1`. The data of the graded transport on the patch (`U'`, `v`,
`c`, `τ'`) extend those on the region `I` (`U`, `w`, `c₀`, the new centers), and the transport has the clauses
(b), (c), (c'), (c'') of `GradedTransport.GradedTransportStatement`.

Then there are weights `g ≥ 0` for the new letters `a'` with the following property. Take any vectors `vo`
of the old code, vectors `vn a' s'` of the new codes, and amplitudes `A` whose squares are the coordinates
`C_1` at the new labels of the message and the old labels of the old seed. Suppose that for all letters `a'`,
shifts `s'` and characters `k` the old product maps the columns `charCol` to `B W` of the new product on the
new vectors. Then the old product applied to the old code is the exact positive combination of all these
terms, with the weights `g a' / (number of shifts * number of characters)`. -/
theorem exists_exact_average (q : ℕ) [NeZero q] (C : ℝ) : ∃ X₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {X N m : ℕ} {I U' : Finset V} {U : Finset I} {v : V → Fin q} {c τ' : V → Matrix (Fin q) (Fin q) ℂ}
    {w : I → Fin q} {δ : I → ℝ} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {a : I → Fin q × Fin q}
    {Ωc : (I → Fin q × Fin q) → ℕ → Op V q} {Cc : (I → Fin q × Fin q) → (I → Fin q × Fin q) → ℕ → ℂ}
    {𝒜 : Type} [Fintype 𝒜] {Sα : 𝒜 → Finset V} {b : 𝒜 → ℝ} {Wα : 𝒜 → (I → Fin q × Fin q) → Op V q},
    X₀ ≤ X →
    -- the data on the patch extend the data on the region
    (∀ x : I, (x : V) ∈ U' ↔ x ∈ U) → (∀ x : I, x ∉ U → c x = c₀ x ∧ τ' x = nextCenter m c₀ σ a x) →
    -- the hypotheses of `PatchVisitStatement`
    (#I : ℝ) ≤ C * X ^ 2 → (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m →
    (∀ x : I, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1) →
    (∀ x : I, x ∉ U → 0 < δ x ∧ δ x ≤ (X : ℝ) ^ (-20 : ℝ) ∧
      ‖c₀ x - noisyLetter (δ x) (w x)‖ ≤ δ x / (64 * q ^ 2) ∧ σ ≤ δ x / (64 * q ^ 2)) →
    0 < σ → σ ≤ 1 → 0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ →
    Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
    -- (b), (c), (c'), (c'') of `GradedTransportStatement`
    (∀ α, Sα α ⊆ I ∧ Disjoint (Sα α) U' ∧ (#(Sα α) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ 0 ≤ b α) →
    ∑ α, Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(Sα α)) * b α ≤ (X : ℝ) ^ (-10 : ℝ) →
    (∀ z, (∀ α, (Wα α z).IsHermitian ∧ SupportedOn (Sα α) (Wα α z) ∧ ‖Wα α z‖ ≤ b α) ∧
      evalP N (Ωc z) 1 = gdens U' I (newOne v τ' σ') z 1 +
        ∑ α, Wα α z * prodDens (I \ Sα α) (gsite U' I (newOne v τ' σ') z 1)) →
    (∀ z (t : ℂ), ∑ w, ((plaw q m a w : ℂ) * evalP N (Cc z w) t) • gdens U' I (oldOne v c σ) w t =
      evalP N (Ωc z) t) →
    (∀ z w n, star (Cc z w n) = Cc z w n) →
    (∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I) (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, (#(Tl i) : ℝ) ≤ n + (X : ℝ) ^ (3 / 4 : ℝ) ∧ (∀ x ∈ Tl i, (x : V) ∉ U') ∧
        ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧ ∀ w, Cc z w n = ∑ i, f i w) →
    ∃ g : (I → Fin q × Fin q) → ℝ, (∀ a', 0 ≤ g a') ∧
      ∀ {S Y' : Type} [Fintype S] [DecidableEq S] [Fintype Y'] [DecidableEq Y']
        (Mg : I → Matrix (Fin (m + 2)) S (ZMod q)) (s : I → Fin (m + 2) → ZMod q)
        (vo : Word (S ⊕ (S ⊕ Y')) q → Word I q → ℂ)
        (vn : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Word (S ⊕ Y') q → Word I q → ℂ)
        (A : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Word S q → Word (S ⊕ Y') q → ℂ)
        {G G' : Op V q} {B W : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Word S q → Op V q},
        (∀ a' s' l y, ‖A a' s' l y‖ ^ 2 =
          (evalP N (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) 1).re) →
        (∀ a' s' k, G * cols I (charCol I vo (A a' s') k) =
          B a' s' k * W a' s' k * (G' * cols I (vn a' s'))) →
        ∀ ω : Op V q, SupportedOn Iᶜ ω → G * (embed I (codeDensity vo) * ω) * Gᴴ =
          ∑ e : (I → Fin q × Fin q) × (I → Fin (m + 2) → ZMod q) × Word S q,
            ((g e.1 / (Fintype.card (I → Fin (m + 2) → ZMod q) * Fintype.card (Word S q)) : ℝ) : ℂ) •
              (B e.1 e.2.1 e.2.2 * W e.1 e.2.1 e.2.2 * G' * (embed I (codeDensity (vn e.1 e.2.1)) * ω) *
                G'ᴴ * (W e.1 e.2.1 e.2.2)ᴴ * (B e.1 e.2.1 e.2.2)ᴴ) := by
  obtain ⟨X₀, hX₀, H⟩ := exists_numbers q C
  refine ⟨X₀, ?_⟩
  intro V _ _ X N m I U' U v c τ' w δ c₀ σ σ' a Ωc Cc 𝒜 _ Sα b Wα hX hU hcτ hI hm hc₀ hδ hσ hσ1 hσ' hσσ' hlog
    hS hb hW hC hreal hfew
  obtain ⟨hσ'1, hθ, hlaw⟩ := H hX hI hm hσ1 hσ' hσσ' hlog
  have hX2 : 2 ≤ X := hX₀.trans hX
  have hUx {x : V} (hx : x ∈ I) (hxU : x ∉ U') : (⟨x, hx⟩ : I) ∉ U := fun h => hxU ((hU ⟨x, hx⟩).mpr h)
  have hX20 : (X : ℝ) ^ (-20 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by have : (2 : ℝ) ≤ X := by exact_mod_cast hX2
        linarith) (by norm_num)
  -- the new centers only depend on the old center at the same site
  have hnext (x : I) (hx : x ∉ U) : nextCenter m (fun y : I => c y) σ a x = nextCenter m c₀ σ a x := by
    rw [nextCenter, nextCenter, (hcτ x hx).1]
  obtain ⟨g, hg0, hg⟩ := exists_weights (v := v) (c₀ := c) (τ' := τ') (σ := σ) (σ' := σ') (a₀ := a)
    (fun x hx hxU => by rw [(hcτ ⟨x, hx⟩ (hUx hx hxU)).1]; exact (hc₀ _).2) hσ.ne'
    (fun x hxU => by
      have hx : x ∉ U := fun h => hxU ((hU x).mpr h)
      rw [(hcτ x hx).2, hnext x hx])
    (fun x hx hxU => by
      have hx' := hUx hx hxU
      obtain ⟨h1, h2, h3, h4⟩ := hδ ⟨x, hx⟩ hx'
      rw [(hcτ ⟨x, hx⟩ hx').2]
      exact nextCenter_posSemidef (hc₀ _).1 hσ.le h1 (h2.trans hX20) h3 h4)
    hσ' hσ'1 hX2 hlaw hθ hS hb hW hC hreal hfew
  refine ⟨g, hg0, fun {S Y'} _ _ _ _ Mg s vo vn A {G G' B W} hA hfac ω hω => ?_⟩
  refine conj_codeDensity_eq_sum I vo vn A g (fun l y => ?_) hfac hω
  rw [← hg Mg (seedOf y) (shortLabel Mg a (digits l) s)]
  exact sum_congr rfl fun a' _ => by rw [sum_congr rfl fun s' _ => hA a' s' l y]

end Main

end VisitAverage
end GibbsDepth
