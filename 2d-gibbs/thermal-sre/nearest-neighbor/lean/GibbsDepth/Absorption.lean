import GibbsDepth.LocalStability
import GibbsDepth.ScaleForm
import GibbsDepth.BlocksAux
import GibbsDepth.LocalUpdatesEnsemble

/-!
# Absorption of weak local gates, and mixtures of circuit states

A product of weak local gates is applied to a noisy product density. If the gates are much closer to the
identity than `δ ^ s`, where `δ` is the noise and `s` the number of sites of a gate, then the result is
exactly a combination with nonnegative weights of pure product states. So the gates disappear, and only the
classical probabilities change. This is Lemma 24 for the noise of Lemma 25.

## Product vectors and circuit states

* `prodVec b`: the product vector with the one-site vectors `b x`. By `exists_layer_prodVec` a product vector
  of unit vectors is `B |0⟩` with one layer `B` of one-site unitaries.
* `ProductSum A`: `A` is a finite combination with nonnegative weights of the projectors on product vectors
  of unit vectors. `ProductSum.of_sum`: the vectors need not be normalized. `ProductSum.of_posSemidef`: this
  holds for every product of positive semidefinite one-site matrices.
* `CircuitSum d A`: `A` is a finite combination with nonnegative weights of the projectors on `U |0⟩`, where
  the `U` are circuits of depth at most `d`. This property is monotone in `d` (`CircuitSum.mono`), closed
  under sums and nonnegative multiples (`CircuitSum.sum`, `CircuitSum.smul`), and under conjugation with
  circuits (`CircuitSum.conj`). `ProductSum.circuitSum`: a combination of product states has depth one.
  `CircuitSum.preparable`: a density of this form is prepared without error.

## Absorption

* `noiseMap_productOp`: on a product operator the average map `noiseMap t` of Lemma 24 is a depolarizing map
  at every site, with the rate `noiseRate q t ≤ (q t)²`.
* `absorption_of_le`: **the absorption** for products of positive one-site matrices `p x`. At the sites of
  the gates `p x` has to be at least `δ (Tr p x) / q`. There is no condition at the other sites. The constant
  is `absorptionConst q = 12 q² stabilityConst q`, and `δ ≤ 1` is arbitrary.
* `absorption`: the same for the noisy input `noisyDens δ w R` of a branch.
* `absorption_circuitSum`: the result as a mixture of circuit states, after a circuit `U` of depth `d`.

**The proof.** Choose `t` with `t² = δ / (4 q²)`. Then the rate of `noiseMap t` is at most `δ`, so `p` is the
image of another product of positive matrices under this map. By `local_stability` the gates and `noiseMap t`
together are a combination with positive weights of congruences with product matrices. They map product
vectors to product vectors. At the sites without gates the average is not needed, and it is removed with a
partial trace.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Product vectors -/

section ProdVec
variable {V : Type*} [Fintype V] {q : ℕ}

/-- **The product vector** with the one-site vectors `b x`. -/
def prodVec (b : V → Fin q → ℂ) : Word V q → ℂ := fun w => ∏ x, b x (w x)

theorem prodVec_apply (b : V → Fin q → ℂ) (w : Word V q) : prodVec b w = ∏ x, b x (w x) := rfl

variable [DecidableEq V]

/-- A product of one-site matrices maps product vectors to product vectors. -/
theorem productOp_mulVec_prodVec (M : V → Matrix (Fin q) (Fin q) ℂ) (b : V → Fin q → ℂ) :
    productOp M *ᵥ prodVec b = prodVec fun x => M x *ᵥ b x := by
  ext i
  simp only [mulVec, dotProduct, productOp_apply, prodVec]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun w _ => prod_mul_distrib.symm

omit [DecidableEq V] in
theorem prodVec_smul (c : V → ℂ) (b : V → Fin q → ℂ) :
    prodVec (fun x => c x • b x) = (∏ x, c x) • prodVec b := by
  ext w
  simp only [prodVec, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]

/-- The words are product vectors. -/
theorem prodVec_single (w : Word V q) : prodVec (fun x => Pi.single (w x) 1) = Pi.single w 1 := by
  ext i
  rw [prodVec, Pi.single_apply]
  by_cases h : i = w
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ x) (by rw [Pi.single_apply, if_neg hx])

omit [DecidableEq V] in
/-- The projector on a product vector is the product of the one-site projectors. -/
theorem ket_prodVec (b : V → Fin q → ℂ) : ket (prodVec b) = productOp fun x => ket (b x) := by
  ext i j
  simp only [ket, vecMulVec_apply, Pi.star_apply, prodVec, productOp_apply, star_prod, prod_mul_distrib]

theorem vnorm_prodVec (b : V → Fin q → ℂ) : vnorm (prodVec b) = ∏ x, vnorm (b x) := by
  refine (pow_left_inj₀ (vnorm_nonneg _) (prod_nonneg fun x _ => vnorm_nonneg _) two_ne_zero).mp ?_
  rw [vnorm_sq, ← prod_pow]
  simp only [vnorm_sq, prodVec, norm_prod, ← prod_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

end ProdVec

namespace Absorption

/-- The unit vector in the direction of `v`, or an arbitrary unit vector for `v = 0`. -/
def unitize {q : ℕ} [NeZero q] (v : Fin q → ℂ) : Fin q → ℂ :=
  if vnorm v = 0 then Pi.single 0 1 else ((vnorm v)⁻¹ : ℂ) • v

theorem vnorm_unitize {q : ℕ} [NeZero q] (v : Fin q → ℂ) : vnorm (unitize v) = 1 := by
  rw [unitize]
  split_ifs with h
  · refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    rw [vnorm_sq, one_pow, sum_eq_single 0 (fun i _ hi => by simp [hi]) fun h => absurd (mem_univ _) h]
    simp
  · rw [vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg v), inv_mul_cancel₀ h]

theorem smul_unitize {q : ℕ} [NeZero q] (v : Fin q → ℂ) : (vnorm v : ℂ) • unitize v = v := by
  rw [unitize]
  split_ifs with h
  · rw [h, Complex.ofReal_zero, zero_smul, vnorm_eq_zero.mp h]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul]

end Absorption

/-! ### Combinations of product states -/

/-- **Combinations with nonnegative weights of pure product states.** -/
def ProductSum {V : Type*} [Fintype V] {q : ℕ} (A : Op V q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (b : Z → V → Fin q → ℂ), (∀ z, 0 ≤ c z) ∧
    (∀ z x, vnorm (b z x) = 1) ∧ A = ∑ z, (c z : ℂ) • ket (prodVec (b z))

namespace ProductSum
open Absorption
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {A B : Op V q}

/-- The vectors need not be normalized, and the index type is arbitrary. -/
theorem of_sum [NeZero q] {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc : ∀ z, 0 ≤ c z) (b : Z → V → Fin q → ℂ) :
    ProductSum (∑ z, (c z : ℂ) • ket (prodVec (b z))) := by
  have e := Fintype.equivFin Z
  refine ⟨Fin (Fintype.card Z), inferInstance, fun i => c (e.symm i) * (∏ x, vnorm (b (e.symm i) x)) ^ 2,
    fun i x => unitize (b (e.symm i) x), fun i => mul_nonneg (hc _) (sq_nonneg _),
    fun i x => vnorm_unitize _, ?_⟩
  refine (Fintype.sum_equiv e.symm _ _ fun i => ?_).symm
  have h : prodVec (b (e.symm i)) = (∏ x, (vnorm (b (e.symm i) x) : ℂ)) •
      prodVec fun x => unitize (b (e.symm i) x) := by
    rw [← prodVec_smul]
    exact congrArg prodVec (funext fun x => (smul_unitize _).symm)
  rw [h, ket_smul, smul_smul, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.ofReal_mul]

theorem zero : ProductSum (0 : Op V q) := ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun z => z.elim,
  fun z => z.elim, by simp⟩

theorem add (hA : ProductSum A) (hB : ProductSum B) : ProductSum (A + B) := by
  obtain ⟨Z, _, c, b, h₁, h₂, rfl⟩ := hA
  obtain ⟨Z', _, c', b', h₁', h₂', rfl⟩ := hB
  refine ⟨Z ⊕ Z', inferInstance, Sum.elim c c', Sum.elim b b', ?_, ?_, ?_⟩
  · rintro (z | z)
    exacts [h₁ z, h₁' z]
  · rintro (z | z)
    exacts [h₂ z, h₂' z]
  · rw [Fintype.sum_sum_type]
    rfl

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Op V q} (h : ∀ i ∈ s, ProductSum (f i)) :
    ProductSum (∑ i ∈ s, f i) := sum_induction f ProductSum (fun _ _ => add) zero h

theorem smul (hA : ProductSum A) {r : ℝ} (hr : 0 ≤ r) : ProductSum ((r : ℂ) • A) := by
  obtain ⟨Z, _, c, b, h₁, h₂, rfl⟩ := hA
  refine ⟨Z, inferInstance, fun z => r * c z, b, fun z => mul_nonneg hr (h₁ z), h₂, ?_⟩
  rw [smul_sum]
  exact sum_congr rfl fun z _ => by rw [smul_smul, Complex.ofReal_mul]

/-- **Products of positive one-site matrices** are combinations of product states. -/
theorem of_posSemidef [NeZero q] {p : V → Matrix (Fin q) (Fin q) ℂ} (hp : ∀ x, (p x).PosSemidef) :
    ProductSum (productOp p) := by
  -- the columns of the roots
  set S : V → Matrix (Fin q) (Fin q) ℂ := fun x => CkgGap.hermFn (hp x).1 Real.sqrt with hS
  have h₁ : ∀ x, p x = ∑ k, ket fun i => S x i k := fun x => by
    have h₃ : (S x)ᴴ = S x := (CkgGap.hermFn_isHermitian (hp x).1 _).eq
    have h₄ : S x * (S x)ᴴ = p x := by rw [h₃]; exact CkgGap.hermFn_sqrt_sq (hp x)
    rw [← h₄]
    ext i j
    rw [mul_apply, Matrix.sum_apply]
    exact sum_congr rfl fun k _ => by rw [ket, vecMulVec_apply, Pi.star_apply, conjTranspose_apply]
  have h₂ : productOp p = ∑ k : V → Fin q, ((1 : ℝ) : ℂ) • ket (prodVec fun x i => S x i (k x)) := by
    rw [show p = fun x => ∑ k, ket fun i => S x i k from funext h₁, ← LocalStability.sum_productOp]
    exact sum_congr rfl fun k _ => by rw [Complex.ofReal_one, one_smul, ket_prodVec]
  rw [h₂]
  exact of_sum (fun _ => zero_le_one) _

/-- Congruences with products of one-site matrices. -/
theorem congr [NeZero q] (hA : ProductSum A) (M : V → Matrix (Fin q) (Fin q) ℂ) :
    ProductSum (productOp M * A * (productOp M)ᴴ) := by
  obtain ⟨Z, _, c, b, h₁, h₂, rfl⟩ := hA
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_ket_mul, productOp_mulVec_prodVec]
  have h := of_sum (Z := Unit) (c := fun _ => c z) (fun _ => h₁ z) fun _ x => M x *ᵥ b z x
  simpa using h

end ProductSum

/-! ### Combinations of circuit states -/

section Circuits
variable {L q : ℕ} [NeZero L] [NeZero q] {d d' : ℕ} {A B U W : Op (Site L) q}

/-- **Combinations with nonnegative weights of circuit states**: the projectors on the vectors `U |0⟩` for
circuits `U` of depth at most `d`. -/
def CircuitSum (d : ℕ) (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (U : Z → Op (Site L) q), (∀ z, 0 ≤ c z) ∧ (∀ z, HasDepth d (U z)) ∧
    A = ∑ z, (c z : ℂ) • ket (U z *ᵥ Pi.single 0 1)

namespace CircuitSum

theorem _root_.GibbsDepth.HasDepth.mono (h : HasDepth d U) (hd : d ≤ d') : HasDepth d' U :=
  depthOn_univ.mp ((depthOn_univ.mpr h).mono_depth hd)

theorem _root_.GibbsDepth.HasDepth.mul (h : HasDepth d U) (h' : HasDepth d' W) : HasDepth (d + d') (U * W) :=
  depthOn_univ.mp ((depthOn_univ.mpr h).mul (depthOn_univ.mpr h'))

/-- The depth may be enlarged. -/
theorem mono (h : CircuitSum d A) (hd : d ≤ d') : CircuitSum d' A := by
  obtain ⟨Z, _, c, U, h₁, h₂, h₃⟩ := h
  exact ⟨Z, inferInstance, c, U, h₁, fun z => (h₂ z).mono hd, h₃⟩

/-- The index type is arbitrary. -/
theorem of_sum {Z : Type*} [Fintype Z] {c : Z → ℝ} {U : Z → Op (Site L) q} (hc : ∀ z, 0 ≤ c z)
    (hU : ∀ z, HasDepth d (U z)) : CircuitSum d (∑ z, (c z : ℂ) • ket (U z *ᵥ Pi.single 0 1)) := by
  have e := Fintype.equivFin Z
  exact ⟨Fin (Fintype.card Z), inferInstance, fun i => c (e.symm i), fun i => U (e.symm i), fun i => hc _,
    fun i => hU _, (Fintype.sum_equiv e.symm _ _ fun i => rfl).symm⟩

/-- One circuit state. -/
theorem ket (h : HasDepth d U) : CircuitSum d (GibbsDepth.ket (U *ᵥ Pi.single 0 1)) := by
  have := of_sum (Z := Unit) (c := fun _ => 1) (fun _ => zero_le_one) fun _ => h
  simpa using this

theorem zero (d : ℕ) : CircuitSum d (0 : Op (Site L) q) := ⟨Empty, inferInstance, Empty.elim, Empty.elim,
  fun z => z.elim, fun z => z.elim, by simp⟩

theorem add (hA : CircuitSum d A) (hB : CircuitSum d B) : CircuitSum d (A + B) := by
  obtain ⟨Z, _, c, U, h₁, h₂, rfl⟩ := hA
  obtain ⟨Z', _, c', U', h₁', h₂', rfl⟩ := hB
  refine ⟨Z ⊕ Z', inferInstance, Sum.elim c c', Sum.elim U U', ?_, ?_, ?_⟩
  · rintro (z | z)
    exacts [h₁ z, h₁' z]
  · rintro (z | z)
    exacts [h₂ z, h₂' z]
  · rw [Fintype.sum_sum_type]
    rfl

/-- Sums of combinations of circuit states. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Op (Site L) q} (h : ∀ i ∈ s, CircuitSum d (f i)) :
    CircuitSum d (∑ i ∈ s, f i) := sum_induction f (CircuitSum d) (fun _ _ => add) (zero d) h

/-- Nonnegative multiples of combinations of circuit states. -/
theorem smul (hA : CircuitSum d A) {r : ℝ} (hr : 0 ≤ r) : CircuitSum d ((r : ℂ) • A) := by
  obtain ⟨Z, _, c, U, h₁, h₂, rfl⟩ := hA
  refine ⟨Z, inferInstance, fun z => r * c z, U, fun z => mul_nonneg hr (h₁ z), h₂, ?_⟩
  rw [smul_sum]
  exact sum_congr rfl fun z _ => by rw [smul_smul, Complex.ofReal_mul]

/-- **Conjugation with a circuit** adds its depth. -/
theorem conj (hA : CircuitSum d A) (hW : HasDepth d' W) : CircuitSum (d + d') (W * A * Wᴴ) := by
  obtain ⟨Z, _, c, U, h₁, h₂, rfl⟩ := hA
  refine ⟨Z, inferInstance, c, fun z => W * U z, h₁, fun z => (hW.mul (h₂ z)).mono (Nat.add_comm _ _).le, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun z _ => by rw [Matrix.mul_smul, Matrix.smul_mul, mul_ket_mul, mulVec_mulVec]

theorem posSemidef (hA : CircuitSum d A) : A.PosSemidef := by
  obtain ⟨Z, _, c, U, h₁, -, rfl⟩ := hA
  exact posSemidef_sum _ fun z _ => (ket_posSemidef _).smul (Complex.zero_le_real.mpr (h₁ z))

/-- **A density that is a combination of circuit states is prepared without error.** -/
theorem preparable (hA : CircuitSum d A) (htr : trace A = 1) : Preparable d 0 A := by
  obtain ⟨Z, _, c, U, h₁, h₂, rfl⟩ := hA
  have e := Fintype.equivFin Z
  have hv : ∀ z, trace (GibbsDepth.ket (U z *ᵥ Pi.single 0 1)) = 1 := fun z => by
    rw [trace_ket, vnorm_unitary_mulVec (depthOn_univ.mpr (h₂ z)).unitary, vnorm_sq,
      sum_eq_single 0 (fun i _ hi => by simp [hi]) fun h => absurd (mem_univ _) h]
    simp
  have hsum : ∑ z, c z = 1 := by
    rw [trace_sum, sum_congr rfl fun z _ => by rw [trace_smul, hv z, smul_eq_mul, mul_one]] at htr
    exact_mod_cast htr
  refine ⟨Fintype.card Z, fun i => c (e.symm i), fun i => U (e.symm i), fun i => h₁ _,
    (Equiv.sum_comp e.symm c).trans hsum, fun i => h₂ _, ?_⟩
  have h : ∑ i, (c (e.symm i) : ℂ) • (U (e.symm i) * wordState 0 * (U (e.symm i))ᴴ) =
      ∑ z, (c z : ℂ) • GibbsDepth.ket (U z *ᵥ Pi.single 0 1) := by
    rw [← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun i _ => ?_
    have h₃ : (wordState 0 : Op (Site L) q) = GibbsDepth.ket (Pi.single 0 1) := by
      ext a b
      rw [wordState, GibbsDepth.ket, vecMulVec_apply, Matrix.single_apply, Pi.star_apply, Pi.single_apply,
        Pi.single_apply]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, eq_comm]
    rw [h₃, mul_ket_mul]
  rw [h, dtr, sub_self, CkgGap.trNorm_of_posSemidef PosSemidef.zero, trace_zero, Complex.zero_re, zero_div]

end CircuitSum

/-- **A product vector of unit vectors is prepared by one layer of one-site unitaries.** -/
theorem exists_layer_prodVec {b : Site L → Fin q → ℂ} (hb : ∀ x, vnorm (b x) = 1) :
    ∃ M : Site L → Matrix (Fin q) (Fin q) ℂ, (∀ x, M x ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) ∧
      HasDepth 1 (productOp M) ∧ prodVec b = productOp M *ᵥ Pi.single 0 1 := by
  choose M hM hMb using fun x => Blocks.exists_unitary_col (0 : Fin q) (v := b x)
    (by rw [← vnorm_sq, hb x, one_pow])
  refine ⟨M, hM, depthOn_univ.mp (LocalUpdates.depthOn_productOp hM), ?_⟩
  rw [← prodVec_single, productOp_mulVec_prodVec]
  refine congrArg prodVec (funext fun x => funext fun i => ?_)
  rw [Pi.zero_apply, mulVec_single_one, col_apply, hMb]

/-- **Combinations of product states are combinations of circuit states of depth one.** -/
theorem ProductSum.circuitSum (hA : ProductSum A) : CircuitSum 1 A := by
  obtain ⟨Z, _, c, b, h₁, h₂, rfl⟩ := hA
  choose M _ hM hb using fun z => exists_layer_prodVec (h₂ z)
  exact ⟨Z, inferInstance, c, fun z => productOp (M z), h₁, hM, sum_congr rfl fun z _ => by rw [hb]⟩

/-- A circuit after a combination of product states. -/
theorem ProductSum.circuitSum_conj (hA : ProductSum A) (hU : HasDepth d U) :
    CircuitSum (d + 1) (U * A * Uᴴ) :=
  (hA.circuitSum.conj hU).mono (Nat.add_comm _ _).le

end Circuits

/-! ### The average map of Lemma 24 on one site -/

namespace Absorption
open LocalStability

section OneSite
variable {q : ℕ} [NeZero q]

/-- Exchanging the labels of the Weyl operators. -/
def permLabels (π : Equiv.Perm (WeylLabel q)) : NoiseIndex q ≃ NoiseIndex q where
  toFun z := ⟨z.1 ∘ π, mem_noiseVectors.mpr ⟨fun j => (mem_noiseVectors.mp z.2).1 (π j), by
    refine le_of_eq_of_le ?_ (mem_noiseVectors.mp z.2).2
    exact card_equiv π fun j => by simp⟩⟩
  invFun z := ⟨z.1 ∘ π.symm, mem_noiseVectors.mpr ⟨fun j => (mem_noiseVectors.mp z.2).1 (π.symm j), by
    refine le_of_eq_of_le ?_ (mem_noiseVectors.mp z.2).2
    exact card_equiv π.symm fun j => by simp⟩⟩
  left_inv z := Subtype.ext (funext fun j => by simp)
  right_inv z := Subtype.ext (funext fun j => by simp)

/-- The mean of `|z_j|²` for one label `j`. It does not depend on the label. -/
def noiseShare (q : ℕ) [NeZero q] : ℝ := noiseEnergy q / ((q : ℝ) ^ 2 - 1)

theorem card_weylLabel : (Fintype.card (WeylLabel q) : ℝ) = (q : ℝ) ^ 2 - 1 := by
  have h : Fintype.card (WeylLabel q) = q * q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin]
  have h₁ : 1 ≤ q * q := Nat.mul_pos (NeZero.pos q) (NeZero.pos q)
  rw [h, Nat.cast_sub h₁]
  push_cast
  ring

theorem sum_norm_sq (j : WeylLabel q) :
    ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 = Fintype.card (NoiseIndex q) * noiseShare q := by
  have h₁ : ∀ i, ∑ z : NoiseIndex q, ‖z.1 i‖ ^ 2 = ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 := fun i =>
    Fintype.sum_equiv (permLabels (Equiv.swap i j)) _ _ fun z => by
      change _ = ‖z.1 (Equiv.swap i j j)‖ ^ 2
      rw [Equiv.swap_apply_right]
  have hc : (Fintype.card (NoiseIndex q) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₂ : (Fintype.card (NoiseIndex q) : ℝ) * noiseEnergy q =
      ((q : ℝ) ^ 2 - 1) * ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 := by
    rw [noiseEnergy, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, sum_comm, sum_congr rfl fun i _ => h₁ i,
      sum_const, card_univ, nsmul_eq_mul, card_weylLabel]
  have h₃ : (q : ℝ) ^ 2 - 1 ≠ 0 := by
    rw [← card_weylLabel]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
  rw [noiseShare, ← mul_div_assoc, h₂, mul_div_cancel_left₀ _ h₃]

theorem noiseShare_bounds : 0 ≤ noiseShare q ∧ noiseShare q ≤ 1 ∧
    ((q : ℝ) ^ 2 - 1) * noiseShare q = noiseEnergy q := by
  have hc : (0 : ℝ) < Fintype.card (NoiseIndex q) := by exact_mod_cast Fintype.card_pos
  rcases isEmpty_or_nonempty (WeylLabel q) with h | ⟨⟨j⟩⟩
  · have h₁ : noiseEnergy q = 0 := by rw [noiseEnergy]; simp
    simp [noiseShare, h₁]
  · have h₁ := sum_norm_sq j
    have h₂ : ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 ≤ Fintype.card (NoiseIndex q) := by
      refine (sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul, mul_one])
      have h₃ : ‖z.1 j‖ ≤ 1 := (norm_entry_le z j).trans (by split_ifs <;> norm_num)
      exact pow_le_one₀ (norm_nonneg _) h₃
    have h₃ : (0 : ℝ) ≤ ∑ z : NoiseIndex q, ‖z.1 j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have h₄ : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by
      rw [← card_weylLabel]
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
    rw [h₁] at h₂ h₃
    refine ⟨nonneg_of_mul_nonneg_right h₃ hc, ?_, by rw [noiseShare, mul_div_cancel₀ _ h₄.ne']⟩
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hc

/-- **The rate of the average map**: `noiseMap t` acts at every site as `X ↦ (1 - λ) X + λ (Tr X) / q` with
this `λ`. -/
def noiseRate (q : ℕ) [NeZero q] (t : ℝ) : ℝ := t ^ 2 * noiseShare q * (q : ℝ) ^ 2 / norma q t

theorem noiseRate_nonneg (t : ℝ) : 0 ≤ noiseRate q t := by
  have := (noiseShare_bounds (q := q)).1
  have := norma_pos (q := q) t
  unfold noiseRate
  positivity

theorem noiseRate_le (t : ℝ) : noiseRate q t ≤ t ^ 2 * (q : ℝ) ^ 2 := by
  obtain ⟨h₁, h₂, -⟩ := noiseShare_bounds (q := q)
  rw [noiseRate, div_le_iff₀ (norma_pos t)]
  calc t ^ 2 * noiseShare q * (q : ℝ) ^ 2 ≤ t ^ 2 * 1 * (q : ℝ) ^ 2 := by gcongr
    _ = t ^ 2 * (q : ℝ) ^ 2 * 1 := by ring
    _ ≤ t ^ 2 * (q : ℝ) ^ 2 * norma q t := by gcongr; exact one_le_norma t

theorem one_sub_noiseRate (t : ℝ) : 1 - noiseRate q t = (1 - t ^ 2 * noiseShare q) / norma q t := by
  obtain ⟨-, -, h₁⟩ := noiseShare_bounds (q := q)
  have h₂ := norma_pos (q := q) t
  rw [noiseRate, eq_div_iff h₂.ne', sub_mul, div_mul_cancel₀ _ h₂.ne', norma, ← h₁]
  ring

/-- The average of the congruences with the one-site matrices. -/
def siteAvg (t : ℝ) (X : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (Fintype.card (NoiseIndex q) : ℂ)⁻¹ • ∑ z : NoiseIndex q, noiseK t z * X * (noiseK t z)ᴴ

theorem sum_noiseK_mul_star' (t : ℝ) (i k i' l : Fin q) :
    (Fintype.card (NoiseIndex q) : ℂ)⁻¹ * ∑ z : NoiseIndex q, noiseK t z i k * star (noiseK t z i' l) =
      ((1 - noiseRate q t : ℝ) : ℂ) * (if i = k ∧ i' = l then 1 else 0) +
        ((noiseRate q t / q : ℝ) : ℂ) * (if i = i' ∧ k = l then 1 else 0) := by
  have hc : (Fintype.card (NoiseIndex q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hn : ((norma q t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norma_pos t).ne'
  -- the moments
  have h₁ : ∀ p : Fin q × Fin q, (moment t p : ℂ) = Fintype.card (NoiseIndex q) *
      ((t ^ 2 * noiseShare q : ℝ) + if p = 0 then ((1 - t ^ 2 * noiseShare q : ℝ) : ℂ) else 0) := fun p => by
    by_cases hp : p = 0
    · subst hp
      have : moment t (0 : Fin q × Fin q) = Fintype.card (NoiseIndex q) := by
        simp [moment, scale, full]
      rw [this, if_pos rfl, ← Complex.ofReal_add]
      simp
    · have : moment t p = t ^ 2 * (Fintype.card (NoiseIndex q) * noiseShare q) := by
        rw [moment, scale, if_neg hp, ← sum_norm_sq ⟨p, hp⟩]
        congr 1
        exact sum_congr rfl fun z _ => by rw [full, dif_neg hp]
      rw [this, if_neg hp, add_zero]
      push_cast
      ring
  have h₂ : ∑ p : Fin q × Fin q, (moment t p : ℂ) * (siteWeyl p i k * star (siteWeyl p i' l)) =
      Fintype.card (NoiseIndex q) *
        (((t ^ 2 * noiseShare q : ℝ) : ℂ) * (if i = i' ∧ k = l then (q : ℂ) else 0) +
        ((1 - t ^ 2 * noiseShare q : ℝ) : ℂ) * (if i = k ∧ i' = l then 1 else 0)) := by
    rw [← sum_siteWeyl i i' k l, mul_add, mul_sum, mul_sum]
    have h₃ : (Fintype.card (NoiseIndex q) : ℂ) * (((1 - t ^ 2 * noiseShare q : ℝ) : ℂ) *
        (if i = k ∧ i' = l then 1 else 0)) = ∑ p : Fin q × Fin q, if p = 0 then
          (Fintype.card (NoiseIndex q) : ℂ) * ((1 - t ^ 2 * noiseShare q : ℝ) : ℂ) *
            (siteWeyl p i k * star (siteWeyl p i' l)) else 0 := by
      rw [sum_ite_eq' univ, if_pos (mem_univ _), siteWeyl_zero, one_apply, one_apply]
      split_ifs <;> simp_all
    rw [h₃, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [h₁ p]
    split_ifs <;> ring
  rw [sum_noiseK_mul_star, h₂, one_sub_noiseRate, noiseRate]
  push_cast
  split_ifs <;> field_simp <;> ring

/-- **The average map at one site is depolarizing.** -/
theorem siteAvg_eq (t : ℝ) (X : Matrix (Fin q) (Fin q) ℂ) : siteAvg t X =
    ((1 - noiseRate q t : ℝ) : ℂ) • X + (((noiseRate q t / q : ℝ) : ℂ) * trace X) • 1 := by
  ext i j
  have h₁ : ∀ z : NoiseIndex q, (noiseK t z * X * (noiseK t z)ᴴ) i j =
      ∑ l, ∑ k, X k l * (noiseK t z i k * star (noiseK t z j l)) := fun z => by
    rw [mul_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_apply, sum_mul]
    exact sum_congr rfl fun k _ => by rw [conjTranspose_apply]; ring
  rw [siteAvg, Matrix.smul_apply, Matrix.sum_apply, sum_congr rfl fun z _ => h₁ z, sum_comm, smul_eq_mul,
    mul_sum]
  have h₂ : ∀ l, (Fintype.card (NoiseIndex q) : ℂ)⁻¹ * ∑ z : NoiseIndex q, ∑ k, X k l *
      (noiseK t z i k * star (noiseK t z j l)) = ∑ k, X k l *
        (((1 - noiseRate q t : ℝ) : ℂ) * (if i = k ∧ j = l then 1 else 0) +
          ((noiseRate q t / q : ℝ) : ℂ) * (if i = j ∧ k = l then 1 else 0)) := fun l => by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← sum_noiseK_mul_star']
    ring
  rw [sum_congr rfl fun l _ => h₂ l]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single j, sum_eq_single i] <;> simp +contextual [eq_comm, mul_comm]
  · rw [Matrix.smul_apply, one_apply, trace, smul_eq_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_eq_single l]
    · by_cases h : i = j
      · simp only [h, and_self, if_true, diag_apply]; ring
      · simp only [h, false_and, if_false]; ring
    · intro k _ hk
      rw [if_neg fun h => hk h.2, mul_zero, mul_zero]
    · intro h
      exact absurd (mem_univ _) h

theorem siteAvg_one (t : ℝ) : siteAvg t (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [siteAvg_eq, trace_one, Fintype.card_fin, ← add_smul]
  push_cast
  rw [div_mul_cancel₀ _ hq, sub_add_cancel, one_smul]

/-- **The average map has positive preimages.** A positive matrix that is at least `δ (Tr p) / q` is the
image of a positive matrix, if the rate is at most `δ` and less than one. -/
theorem exists_preimage {t δ : ℝ} (h : noiseRate q t ≤ δ) (h₁ : noiseRate q t < 1)
    {p : Matrix (Fin q) (Fin q) ℂ} (hp : p.PosSemidef)
    (hδ : (p - (((δ / q : ℝ) : ℂ) * trace p) • 1).PosSemidef) :
    ∃ σ : Matrix (Fin q) (Fin q) ℂ, σ.PosSemidef ∧ siteAvg t σ = p := by
  set r := noiseRate q t with hr
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr1 : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hr0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨(((1 - r)⁻¹ : ℝ) : ℂ) • (p - (((r / q : ℝ) : ℂ) * trace p) • 1), ?_, ?_⟩
  · refine PosSemidef.smul ?_ (Complex.zero_le_real.mpr hr0)
    have e : p - (((r / q : ℝ) : ℂ) * trace p) • (1 : Matrix (Fin q) (Fin q) ℂ) =
        (p - (((δ / q : ℝ) : ℂ) * trace p) • 1) + ((((δ - r) / q : ℝ) : ℂ) * trace p) • 1 := by
      rw [sub_add, ← sub_smul]
      congr 2
      push_cast
      ring
    rw [e]
    refine hδ.add (PosSemidef.one.smul (mul_nonneg (Complex.zero_le_real.mpr ?_) hp.trace_nonneg))
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · have htr : trace ((((1 - r)⁻¹ : ℝ) : ℂ) • (p - (((r / q : ℝ) : ℂ) * trace p) • 1)) = trace p := by
      rw [trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have e : trace p - ((r / q : ℝ) : ℂ) * trace p * q = ((1 - r : ℝ) : ℂ) * trace p := by
        push_cast
        field_simp
      rw [e, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one, one_mul]
    rw [siteAvg_eq, htr, ← hr, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith),
      Complex.ofReal_one, one_smul, sub_add_cancel]

end OneSite

/-! ### The average map on products -/

section Products
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

theorem noiseMap_eq_siteAvg (t : ℝ) (p : V → Matrix (Fin q) (Fin q) ℂ) :
    noiseMap t (productOp p) = productOp fun x => siteAvg t (p x) := by
  rw [noiseMap_apply]
  have h₁ : ∀ z : V → NoiseIndex q, noiseAll t z * productOp p * (noiseAll t z)ᴴ =
      productOp fun x => noiseK t (z x) * p x * (noiseK t (z x))ᴴ := fun z => by
    rw [noiseAll, productOp_conjTranspose, productOp_mul, productOp_mul]
  rw [sum_congr rfl fun z _ => h₁ z,
    sum_productOp (fun x (a : NoiseIndex q) => noiseK t a * p x * (noiseK t a)ᴴ)]
  simp only [siteAvg]
  rw [productOp_smul, prod_const, card_univ, Fintype.card_fun, inv_pow]
  push_cast
  rfl

/-- The normalized partial trace of a product operator over a set of sites. -/
theorem expect_productOp_set (S : Finset V) (p : V → Matrix (Fin q) (Fin q) ℂ) :
    expect S (productOp p) = productOp fun x => if x ∈ S then (trace (p x) / q) • 1 else p x := by
  induction S using Finset.induction_on with
  | empty => rw [expect_eq_self (by rw [compl_empty]; exact SupportedOn.univ _)]; simp
  | insert x S hx ih =>
    rw [insert_eq, ← expect_expect, ih, expect_productOp]
    congr 1
    funext y
    by_cases h : y = x
    · subst h
      rw [Function.update_self, if_neg hx, if_pos (mem_union_left _ (mem_singleton_self y))]
    · rw [Function.update_of_ne h]
      simp [h]

end Products

end Absorption

open Absorption LocalStability in
/-- **The average map on a product operator** is a depolarizing map at every site. -/
theorem noiseMap_productOp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (t : ℝ)
    (p : V → Matrix (Fin q) (Fin q) ℂ) : noiseMap t (productOp p) = productOp fun x =>
      ((1 - noiseRate q t : ℝ) : ℂ) • p x + (((noiseRate q t / q : ℝ) : ℂ) * trace (p x)) • 1 := by
  rw [noiseMap_eq_siteAvg]
  exact congrArg productOp (funext fun x => siteAvg_eq t (p x))

/-! ### Absorption -/

/-- The constant in `absorption`. It depends only on `q`. -/
def absorptionConst (q : ℕ) [NeZero q] : ℝ := 12 * (q : ℝ) ^ 2 * stabilityConst q

theorem one_le_absorptionConst (q : ℕ) [NeZero q] : 1 ≤ absorptionConst q := by
  have h₁ := one_le_stabilityConst q
  have h₂ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h₃ : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ h₂
  unfold absorptionConst
  nlinarith

section Main
open Absorption LocalStability
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- The absorption for any parameter `t` of the average map. The set `S` contains the sites of all gates. -/
theorem Absorption.aux {p : V → Matrix (Fin q) (Fin q) ℂ} {l : List (Finset V × Op V q)} {S : Finset V}
    {δ t ε : ℝ} {s d : ℕ} (h0 : 0 < t) (h1 : t ≤ 1) (hr : noiseRate q t ≤ δ) (hr1 : noiseRate q t < 1)
    (hp : ∀ x, (p x).PosSemidef) (hδ : ∀ x ∈ S, (p x - (((δ / q : ℝ) : ℂ) * trace (p x)) • 1).PosSemidef)
    (hS : ∀ g ∈ l, SupportedOn S g.2) (hd : 2 ≤ d) (hL : WeakPerturbations (conjChanges l) ε s d)
    (hsmall : (stabilityConst q / t ^ 2) ^ s * ε ≤ 1 / (1000 * d)) :
    ProductSum ((l.map Prod.snd).prod * productOp p * ((l.map Prod.snd).prod)ᴴ) := by
  set W := (l.map Prod.snd).prod with hW
  have hWS : SupportedOn S W := CircAux.list_prod fun A hA => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact hS g hg
  -- the preimage at the sites of the gates
  have hσ : ∀ x, ∃ σ : Matrix (Fin q) (Fin q) ℂ, σ.PosSemidef ∧
      siteAvg t σ = if x ∈ S then p x else 1 := fun x => by
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      exact exists_preimage hr hr1 (hp x) (hδ x hx)
    · rw [if_neg hx]
      exact ⟨1, PosSemidef.one, siteAvg_one t⟩
  choose σ hσ₁ hσ₂ using hσ
  obtain ⟨w, hw, h⟩ := local_stability h0 h1 (L₁ := conjChanges l) (L₂ := []) hd
    (by rwa [List.append_nil]) hsmall
  have h₂ := h (productOp σ)
  have e₁ : perturbProd [] (productOp σ) = productOp σ := by simp [perturbProd]
  rw [e₁, noiseMap_eq_siteAvg, funext hσ₂, perturbProd_conjChanges, conjPair_apply, ← hW] at h₂
  -- the factors at the other sites
  set P := productOp fun x => if x ∈ S then 1 else p x with hP
  have hPS : SupportedOn Sᶜ P := supportedOn_productOp fun x hx => if_pos (by simpa using hx)
  have e₂ : productOp p = productOp (fun x => if x ∈ S then p x else 1) * P := by
    rw [hP, productOp_mul]
    refine congrArg productOp (funext fun x => ?_)
    split_ifs <;> simp
  have hcomm : P * Wᴴ = Wᴴ * P := CircAux.comm hPS (CircAux.conjTranspose hWS) disjoint_compl_left
  have e₃ : W * productOp p * Wᴴ = W * productOp (fun x => if x ∈ S then p x else 1) * Wᴴ * P := by
    rw [e₂, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, hcomm, ← Matrix.mul_assoc]
  -- the partial trace over the other sites
  have hA : SupportedOn S (W * productOp (fun x => if x ∈ S then p x else 1) * Wᴴ) :=
    CircAux.mul (CircAux.mul hWS (supportedOn_productOp fun x hx => if_neg hx)) (CircAux.conjTranspose hWS)
  have h₃ := congrArg (expect Sᶜ) h₂
  rw [expect_compl_eq_self hA, map_sum] at h₃
  rw [e₃, h₃, Matrix.sum_mul]
  refine ProductSum.sum fun z _ => ?_
  rw [map_smul, Matrix.smul_mul]
  refine ProductSum.smul ?_ (hw z).le
  rw [noiseAll, productOp_conjTranspose, productOp_mul, productOp_mul, expect_productOp_set, hP,
    productOp_mul]
  refine ProductSum.of_posSemidef fun x => ?_
  have h₄ : (noiseK t (z x) * σ x * (noiseK t (z x))ᴴ).PosSemidef := (hσ₁ x).mul_mul_conjTranspose_same _
  by_cases hx : x ∈ S
  · simpa [hx] using h₄
  · have h₅ : ∀ c : ℂ, (c • (1 : Matrix (Fin q) (Fin q) ℂ)) * p x = c • p x := fun c => by
      rw [Matrix.smul_mul, Matrix.one_mul]
    simp only [mem_compl, hx, not_false_iff, if_true, if_false, h₅]
    refine (hp x).smul ?_
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact mul_nonneg h₄.trace_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg q)))

/-- **Absorption of weak local gates.** The gates of the list `l` are within `a` of the identity, each of
them has at most `s` sites, and each meets at most `d` of the supports. The input is a product of positive
matrices `p x`, and at the sites of the gates `p x` is at least `δ (Tr p x) / q`. If
`(C / δ) ^ s a ≤ 1 / (1000 d)` with `C = absorptionConst q`, then the gates applied to the input give a
combination with nonnegative weights of pure product states. -/
theorem absorption_of_le {p : V → Matrix (Fin q) (Fin q) ℂ} {δ a : ℝ} {s d : ℕ} {l : List (Finset V × Op V q)}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hd : 2 ≤ d) (hp : ∀ x, (p x).PosSemidef)
    (hpδ : ∀ g ∈ l, ∀ x ∈ g.1, (p x - (((δ / q : ℝ) : ℂ) * trace (p x)) • 1).PosSemidef)
    (hl : ∀ g ∈ l, SupportedOn g.1 g.2 ∧ ‖g.2 - 1‖ ≤ a ∧ #g.1 ≤ s ∧
      l.countP (fun g' => ¬ Disjoint g.1 g'.1) ≤ d)
    (ha : (absorptionConst q / δ) ^ s * a ≤ 1 / (1000 * d)) :
    ProductSum ((l.map Prod.snd).prod * productOp p * ((l.map Prod.snd).prod)ᴴ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : (0 : ℝ) < q := by linarith
  -- the parameter of the average map
  obtain ⟨t, ht⟩ : ∃ t, t = √δ / (2 * q) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; have := Real.sqrt_pos.mpr hδ0; positivity
  have ht2 : t ^ 2 = δ / (4 * (q : ℝ) ^ 2) := by rw [ht, div_pow, Real.sq_sqrt hδ0.le]; ring
  have ht2' : t ^ 2 * (q : ℝ) ^ 2 = δ / 4 := by rw [ht2]; field_simp
  have ht1 : t ≤ 1 := by
    have h₁ : t ^ 2 ≤ 1 := by
      rw [ht2, div_le_one (by positivity)]
      nlinarith [one_le_pow₀ hq1 (n := 2)]
    nlinarith
  have hr := noiseRate_le (q := q) t
  rw [ht2'] at hr
  have hstab := one_le_stabilityConst q
  by_cases hs : s = 0
  · -- gates without sites are numbers
    subst hs
    have h₁ : ∀ g ∈ l, ∃ c : ℂ, g.2 = c • 1 := fun g hg => by
      have h₂ := (hl g hg).1
      rw [card_eq_zero.mp (Nat.le_zero.mp (hl g hg).2.2.1)] at h₂
      refine ⟨g.2 0 0, ?_⟩
      ext i j
      rw [Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs with hij
      · rw [mul_one]
        exact h₂.same i j 0 0 (fun x _ => congrFun hij x) (fun _ _ => rfl)
          (fun x hx => absurd hx (notMem_empty x)) fun x hx => absurd hx (notMem_empty x)
      · rw [mul_zero]
        exact h₂.zero i j fun h => hij (funext fun x => h x (notMem_empty x))
    have h₂ : ∃ c : ℂ, (l.map Prod.snd).prod = c • 1 := by
      clear hl hpδ ha
      induction l with
      | nil => exact ⟨1, by simp⟩
      | cons g l ih =>
        obtain ⟨c, hc⟩ := ih fun g' hg' => h₁ g' (List.mem_cons_of_mem _ hg')
        obtain ⟨c', hc'⟩ := h₁ g List.mem_cons_self
        exact ⟨c' * c, by rw [List.map_cons, List.prod_cons, hc, hc', smul_mul_smul_comm, one_mul]⟩
    obtain ⟨c, hc⟩ := h₂
    rw [hc, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact (ProductSum.of_posSemidef hp).smul (sq_nonneg _)
  -- the size of the perturbations
  have hC : 1 ≤ absorptionConst q / δ := by
    rw [le_div_iff₀ hδ0, one_mul]
    exact hδ1.trans (one_le_absorptionConst q)
  have hd0 : (0 : ℝ) < 1 / (1000 * d) := by have : 0 < d := by omega
                                            positivity
  have ha' : (absorptionConst q / δ) ^ s * max a 0 ≤ 1 / (1000 * d) := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, mul_zero]; exact hd0.le
    · rwa [max_eq_left h]
  have ha1 : max a 0 ≤ 1 := by
    have h₁ : max a 0 ≤ (absorptionConst q / δ) ^ s * max a 0 :=
      le_mul_of_one_le_left (le_max_right _ _) (one_le_pow₀ hC)
    have h₂ : 1 / (1000 * (d : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hweak : WeakPerturbations (conjChanges l) (3 * max a 0) s d :=
    weakPerturbations_conjChanges ha1 fun g hg =>
      ⟨(hl g hg).1, (hl g hg).2.1.trans (le_max_left _ _), (hl g hg).2.2⟩
  refine Absorption.aux (δ := δ) (S := {x | ∃ g ∈ l, x ∈ g.1}) ht0 ht1 (by linarith) (by linarith) hp
    (fun x hx => ?_) (fun g hg => ?_) hd hweak ?_
  · obtain ⟨g, hg, hx⟩ := (mem_filter_univ x).mp hx
    exact hpδ g hg x hx
  · exact CircAux.mono (hl g hg).1 fun x hx => (mem_filter_univ x).mpr ⟨g, hg, hx⟩
  · refine le_trans ?_ ha'
    have e : absorptionConst q / δ = 3 * (stabilityConst q / t ^ 2) := by
      rw [ht2, absorptionConst]
      field_simp
      ring
    rw [e, mul_pow]
    have h₁ : (3 : ℝ) ≤ 3 ^ s := le_self_pow₀ (by norm_num) hs
    have h₂ : 0 ≤ (stabilityConst q / t ^ 2) ^ s * max a 0 := by
      have := le_max_right a 0
      positivity
    calc (stabilityConst q / t ^ 2) ^ s * (3 * max a 0) =
          3 * ((stabilityConst q / t ^ 2) ^ s * max a 0) := by ring
      _ ≤ 3 ^ s * ((stabilityConst q / t ^ 2) ^ s * max a 0) := mul_le_mul_of_nonneg_right h₁ h₂
      _ = _ := by ring

theorem Absorption.trace_noisyDens (δ : ℝ) (w : Word V q) (R : Finset V) (x : V) :
    trace (noisyDens δ w R x) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [noisyDens]
  split_ifs
  · rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hq]
  · rw [trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring

/-- The noisy input is a product of positive matrices, and it is at least `δ / q` at every site. -/
theorem Absorption.noisyDens_spec {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (w : Word V q) (R : Finset V) (x : V) :
    (noisyDens δ w R x).PosSemidef ∧
      (noisyDens δ w R x - (((δ / q : ℝ) : ℂ) * trace (noisyDens δ w R x)) • 1).PosSemidef := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsingle : (Matrix.single (w x) (w x) (1 : ℂ)).PosSemidef := by
    rw [← diagonal_single]
    refine PosSemidef.diagonal fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  have key : (noisyDens δ w R x - (((δ / q : ℝ) : ℂ) * trace (noisyDens δ w R x)) • 1).PosSemidef := by
    rw [trace_noisyDens, mul_one, noisyDens]
    split_ifs
    · rw [← sub_smul]
      refine PosSemidef.one.smul ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
      refine Complex.zero_le_real.mpr (sub_nonneg.mpr ?_)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hδ1
    · rw [add_sub_cancel_right]
      exact hsingle.smul (Complex.zero_le_real.mpr (by linarith))
  refine ⟨?_, key⟩
  have h₁ : (((δ / q : ℝ) : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))
  have h := key.add h₁
  rw [trace_noisyDens, mul_one, sub_add_cancel] at h
  exact h

/-- **Absorption for the noisy input of a branch.** The sites in `R` are maximally mixed, and the others are
in the state `(1 - δ) |w x⟩⟨w x| + δ / q`. -/
theorem absorption_noisyDens (w : Word V q) (R : Finset V) {δ a : ℝ} {s d : ℕ} (l : List (Finset V × Op V q))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hd : 2 ≤ d)
    (hl : ∀ g ∈ l, SupportedOn g.1 g.2 ∧ ‖g.2 - 1‖ ≤ a ∧ #g.1 ≤ s ∧
      l.countP (fun g' => ¬ Disjoint g.1 g'.1) ≤ d)
    (ha : (absorptionConst q / δ) ^ s * a ≤ 1 / (1000 * d)) :
    ProductSum ((l.map Prod.snd).prod * productOp (noisyDens δ w R) * ((l.map Prod.snd).prod)ᴴ) :=
  absorption_of_le hδ0 hδ1 hd (fun x => (Absorption.noisyDens_spec hδ0.le hδ1 w R x).1)
    (fun _ _ x _ => (Absorption.noisyDens_spec hδ0.le hδ1 w R x).2) hl ha

end Main

/-- **Absorption of weak local gates into the classical probabilities.** A product of weak local gates is
applied to a noisy product density. If the gates are much closer to the identity than `δ` to the number of
their sites, then the result is exactly a combination with nonnegative weights of pure product states. The
constant `C` depends only on `q`. -/
theorem absorption (q : ℕ) [NeZero q] : ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (w : Word V q) (R : Finset V) {δ a : ℝ} {s d : ℕ} (l : List (Finset V × Op V q)), 0 < δ → δ ≤ 1 → 2 ≤ d →
    (∀ p ∈ l, SupportedOn p.1 p.2 ∧ ‖p.2 - 1‖ ≤ a ∧ #p.1 ≤ s ∧
      l.countP (fun p' => ¬ Disjoint p.1 p'.1) ≤ d) → (C / δ) ^ s * a ≤ 1 / (1000 * d) →
    ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (b : Z → V → Fin q → ℂ), (∀ z, 0 ≤ c z) ∧
      (∀ z x, vnorm (b z x) = 1) ∧ (l.map Prod.snd).prod * productOp (noisyDens δ w R) *
        ((l.map Prod.snd).prod)ᴴ = ∑ z, (c z : ℂ) • ket (prodVec (b z)) :=
  ⟨absorptionConst q, one_le_absorptionConst q, fun w R _ _ _ _ l hδ0 hδ1 hd hl ha =>
    absorption_noisyDens w R l hδ0 hδ1 hd hl ha⟩

/-- **Absorption on the torus.** A circuit `U` of depth `d₀` is applied to a noisy product density with weak
local gates. The result is a mixture of circuit states of depth `d₀ + 1`. -/
theorem absorption_circuitSum {L q : ℕ} [NeZero L] [NeZero q] {d₀ : ℕ} {U : Op (Site L) q}
    (hU : HasDepth d₀ U) (w : Word (Site L) q) (R : Finset (Site L)) {δ a : ℝ} {s d : ℕ}
    (l : List (Finset (Site L) × Op (Site L) q)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hd : 2 ≤ d)
    (hl : ∀ g ∈ l, SupportedOn g.1 g.2 ∧ ‖g.2 - 1‖ ≤ a ∧ #g.1 ≤ s ∧
      l.countP (fun g' => ¬ Disjoint g.1 g'.1) ≤ d)
    (ha : (absorptionConst q / δ) ^ s * a ≤ 1 / (1000 * d)) :
    CircuitSum (d₀ + 1) (U * ((l.map Prod.snd).prod * productOp (noisyDens δ w R) *
      ((l.map Prod.snd).prod)ᴴ) * Uᴴ) :=
  (absorption_noisyDens w R l hδ0 hδ1 hd hl ha).circuitSum_conj hU

end GibbsDepth
