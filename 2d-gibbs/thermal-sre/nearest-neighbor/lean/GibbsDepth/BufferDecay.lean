import GibbsDepth.PressureIntegral
import GibbsDepth.Twirl
import JointAreaLaws.ProductFormula
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decay of the pressure defect across a buffer (Lemma 8)

Main results, for `K = ∑ e ∈ E, k e` on three systems `A`, `B`, `C` such that no term meets both ends:

* `buffer_decay_groups`: Eq. (136) on a tensor product of groups with arbitrary finite local spaces. `A` and
  `C` are single groups, and the constants depend only on the number `κ` of groups in one term.
* `buffer_decay`: Eq. (136) for spins. `A` and `C` are disjoint finite sets and the constants
  `decayConst q κ` and `decayRate q κ` depend only on `q` and `κ`.
* `buffer_cmi_decay_groups`, `buffer_cmi_decay`: the conditional mutual information `I(A : C | B)` of the
  Gibbs state of `K` obeys the same bounds. `buffer_cmi_decay_torus` is the case of `Interaction.gibbs`.

In the first two the states `X` on `AB` and `Y` on `BC` only have the same reduction to `B`. The terms inside
one end are arbitrary. The bound is a sum over the terms `e` that cross from `A` into `B`, with the factor
`exp(-c r e / (1 + b))`, where `r e` is at most the number of interaction steps from `e` to `C`.

Definitions used in these statements:

* `GOp R` is the matrix algebra on `∀ g, R g`, `tens U` is the product operator `⨂ g, U g`, and `site g u`
  acts on one group. `LocalOn Z O` says that `O` acts on the groups in `Z`, see `localOn_iff_kronecker`.
* `piNorm` is the norm `π`, `Terms` and `SpinTerms` are the hypotheses on the terms.
* `Connects` and `SpinConnects` are chains of interaction terms that avoid `A` and lead to `C`.
* `tri` and `spinTri` order the tensor factors as `(A × B) × C`.

## The proof, and a correction to the paper

As in the paper, `e^{-itK}` is approximated by product-formula slices, and the ordered norm of the product is
estimated gate by gate with weights on the groups (`Suffixes`, `slice_step`, `gnu_pow_le`). The weights stay
below the explicit supersolution `(e^{λv} - 1) e^{-ρ}` of (145), where `ρ` is the distance to `C`
(`supersolution`, `distProfile`). This gives `gnu_exp_le`, which replaces (144)–(146).

The paper states (140) for the commutator `[V, U] = V U - U V`, and uses `[V G, U] = [V, G U Gᴴ] G` in (142)
for a gate `G` inside `B`. This identity fails unless `G` and `U` commute, and (140) fails with it: the
weights stay zero for a gate `V` inside `B`, but `V` need not commute with `U`. The argument is correct for
the operator `defect V V' U = V U - (V' U V'ᴴ) V`, where `V'` is the product of the gates in `V` that do not
meet `C`. It obeys (142) and (143) exactly, and also the product rule behind (141), because `V' U V'ᴴ` acts on
`AB` and is absorbed on the left by the ordered norm.
-/


noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ## Operators on a tensor product of groups -/

namespace BufferDecay
section Groups
variable {G : Type} [Fintype G] [DecidableEq G] {R : G → Type} [∀ g, Fintype (R g)]
  [∀ g, DecidableEq (R g)]

/-- The operators on the tensor product of the local spaces `R g`. -/
abbrev GOp (R : G → Type) := Matrix (∀ g, R g) (∀ g, R g) ℂ

/-- The product operator `⨂ g, U g`. -/
def tens (U : ∀ g, Matrix (R g) (R g) ℂ) : GOp R := of fun x y => ∏ g, U g (x g) (y g)

omit [DecidableEq G] [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tens_apply (U : ∀ g, Matrix (R g) (R g) ℂ) (x y : ∀ g, R g) :
    tens U x y = ∏ g, U g (x g) (y g) := rfl

omit [DecidableEq G] [∀ g, Fintype (R g)] in
theorem tens_one : tens (1 : ∀ g, Matrix (R g) (R g) ℂ) = 1 := by
  ext x y
  simp only [tens_apply, Pi.one_apply, one_apply, Fintype.prod_ite_zero, prod_const_one, funext_iff]

omit [∀ g, DecidableEq (R g)] in
theorem tens_mul (U W : ∀ g, Matrix (R g) (R g) ℂ) : tens (U * W) = tens U * tens W := by
  ext x y
  simp only [mul_apply, tens_apply, Pi.mul_apply, ← prod_mul_distrib, Fintype.prod_sum]

/-- `tens` as a homomorphism of monoids. -/
def tensHom : (∀ g, Matrix (R g) (R g) ℂ) →* GOp R where
  toFun := tens
  map_one' := tens_one
  map_mul' := tens_mul

omit [DecidableEq G] [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tens_conjTranspose (U : ∀ g, Matrix (R g) (R g) ℂ) : (tens U)ᴴ = tens fun g => (U g)ᴴ := by
  ext x y
  simp [tens_apply]

/-- The operator that acts as `u` on the group `g` and as the identity on all other groups. -/
def site (g : G) (u : Matrix (R g) (R g) ℂ) : GOp R := tens (Pi.mulSingle g u)

omit [∀ g, Fintype (R g)] in
theorem site_one (g : G) : site g (1 : Matrix (R g) (R g) ℂ) = 1 := by
  rw [site, Pi.mulSingle_one, tens_one]

theorem site_mul (g : G) (u v : Matrix (R g) (R g) ℂ) : site g (u * v) = site g u * site g v := by
  rw [site, Pi.mulSingle_mul, tens_mul]; rfl

omit [∀ g, Fintype (R g)] in
theorem site_conjTranspose (g : G) (u : Matrix (R g) (R g) ℂ) : (site g u)ᴴ = site g uᴴ := by
  rw [site, tens_conjTranspose, site]
  congr 1
  funext i
  rcases eq_or_ne i g with rfl | hi
  · simp
  · simp [Pi.mulSingle_eq_of_ne hi]

theorem site_commute {g h : G} (hgh : g ≠ h) (u : Matrix (R g) (R g) ℂ) (v : Matrix (R h) (R h) ℂ) :
    Commute (site g u) (site h v) := by
  have := (Pi.mulSingle_commute hgh u v).map (tensHom (R := R))
  exact this

theorem tens_eq_site_mul (g : G) (U : ∀ g, Matrix (R g) (R g) ℂ) :
    tens U = site g (U g) * tens (Function.update U g 1) := by
  rw [site, ← tens_mul]
  congr 1
  funext h
  rcases eq_or_ne h g with rfl | hh
  · simp
  · simp [hh]

theorem tens_eq_mul_site (g : G) (U : ∀ g, Matrix (R g) (R g) ℂ) :
    tens U = tens (Function.update U g 1) * site g (U g) := by
  rw [site, ← tens_mul]
  congr 1
  funext h
  rcases eq_or_ne h g with rfl | hh
  · simp
  · simp [hh]

theorem site_conj (g : G) (U : ∀ g, Matrix (R g) (R g) ℂ) (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ))
    (u : Matrix (R g) (R g) ℂ) :
    tens U * site g u * (tens U)ᴴ = site g (U g * u * (U g)ᴴ) := by
  rw [tens_conjTranspose, site, ← tens_mul, ← tens_mul, site]
  congr 1
  funext h
  rcases eq_or_ne h g with rfl | hh
  · simp
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hh, Matrix.mul_one]
    exact Unitary.mul_star_self_of_mem (hU h)

/-- `U` consists of unitaries, and it is the identity outside `Z`. -/
structure IsProd (Z : Finset G) (U : ∀ g, Matrix (R g) (R g) ℂ) : Prop where
  unit : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)
  one : ∀ g ∉ Z, U g = 1

omit [Fintype G] [DecidableEq G] in
theorem isProd_one (Z : Finset G) : IsProd Z (1 : ∀ g, Matrix (R g) (R g) ℂ) :=
  ⟨fun _ => one_mem _, fun _ _ => rfl⟩

omit [Fintype G] in
theorem isProd_mulSingle {Z : Finset G} {g : G} (hg : g ∈ Z) {u : Matrix (R g) (R g) ℂ}
    (hu : u ∈ unitary (Matrix (R g) (R g) ℂ)) : IsProd Z (Pi.mulSingle g u) := by
  refine ⟨fun h => ?_, fun h hh => ?_⟩
  · rcases eq_or_ne h g with rfl | hh
    · simpa using hu
    · rw [Pi.mulSingle_eq_of_ne hh]; exact one_mem _
  · exact Pi.mulSingle_eq_of_ne (fun e : h = g => hh (e ▸ hg)) _

omit [Fintype G] [DecidableEq G] in
theorem IsProd.mul {Z : Finset G} {U W : ∀ g, Matrix (R g) (R g) ℂ} (hU : IsProd Z U)
    (hW : IsProd Z W) : IsProd Z (U * W) :=
  ⟨fun g => mul_mem (hU.unit g) (hW.unit g), fun g hg => by
    rw [Pi.mul_apply, hU.one g hg, hW.one g hg, Matrix.mul_one]⟩

omit [Fintype G] [DecidableEq G] in
theorem IsProd.star {Z : Finset G} {U : ∀ g, Matrix (R g) (R g) ℂ} (hU : IsProd Z U) :
    IsProd Z fun g => (U g)ᴴ :=
  ⟨fun g => Unitary.star_mem (hU.unit g), fun g hg => by rw [hU.one g hg, conjTranspose_one]⟩

theorem tens_mem_unitary {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) : tens U ∈ unitary (GOp R) := by
  refine mem_unitaryGroup_iff.mpr ?_
  rw [star_eq_conjTranspose, tens_conjTranspose, ← tens_mul, ← tens_one]
  exact congrArg tens (funext fun g => Unitary.mul_star_self_of_mem (hU g))

theorem site_mem_unitary (g : G) {u : Matrix (R g) (R g) ℂ}
    (hu : u ∈ unitary (Matrix (R g) (R g) ℂ)) : site g u ∈ unitary (GOp R) :=
  tens_mem_unitary (isProd_mulSingle (mem_singleton_self g) hu).unit

/-! ### Supports -/

/-- `O` acts as the identity on the groups outside `Z`: it commutes with every operator on one of them. -/
def LocalOn (Z : Finset G) (O : GOp R) : Prop := ∀ g ∉ Z, ∀ u : Matrix (R g) (R g) ℂ, Commute O (site g u)

namespace LocalOn
variable {Z Z' : Finset G} {O O' : GOp R}

theorem mono (h : LocalOn Z O) (hZ : Z ⊆ Z') : LocalOn Z' O := fun g hg => h g fun h' => hg (hZ h')

theorem mul (h : LocalOn Z O) (h' : LocalOn Z O') : LocalOn Z (O * O') := fun g hg u =>
  (h g hg u).mul_left (h' g hg u)

theorem smul (h : LocalOn Z O) (c : ℂ) : LocalOn Z (c • O) := fun g hg u => (h g hg u).smul_left c

theorem exp (h : LocalOn Z O) : LocalOn Z (NormedSpace.exp O) := fun g hg u => (h g hg u).exp_left

theorem tens {U : ∀ g, Matrix (R g) (R g) ℂ} (hU : ∀ g ∉ Z, U g = 1) :
    LocalOn Z (BufferDecay.tens U) := fun g hg u => by
  have h : Commute U (Pi.mulSingle g u) := by
    refine funext fun h => ?_
    rcases eq_or_ne h g with rfl | hh
    · simp [hU h hg]
    · simp [Pi.mulSingle_eq_of_ne hh]
  exact h.map (tensHom (R := R))

theorem site {g : G} (hg : g ∈ Z) (u : Matrix (R g) (R g) ℂ) : LocalOn Z (BufferDecay.site g u) :=
  LocalOn.tens fun h hh => Pi.mulSingle_eq_of_ne (fun e : h = g => hh (e ▸ hg)) _

/-- Conjugation by a product unitary does not change the support. -/
theorem conj (h : LocalOn Z O) {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) :
    LocalOn Z ((BufferDecay.tens U)ᴴ * O * BufferDecay.tens U) := by
  intro g hg u
  set P := BufferDecay.tens U
  have h1 : P * Pᴴ = 1 := Unitary.mul_star_self_of_mem (tens_mem_unitary hU)
  have h2 : Pᴴ * P = 1 := Unitary.star_mul_self_of_mem (tens_mem_unitary hU)
  have h3 := h g hg (U g * u * (U g)ᴴ)
  rw [← site_conj g U hU u] at h3
  have e1 : Pᴴ * O * P * BufferDecay.site g u = Pᴴ * (O * (P * BufferDecay.site g u * Pᴴ)) * P := by
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
  have e2 : BufferDecay.site g u * (Pᴴ * O * P) = Pᴴ * (P * BufferDecay.site g u * Pᴴ * O) * P := by
    rw [← Matrix.one_mul (BufferDecay.site g u * (Pᴴ * O * P)), ← h2]
    simp only [Matrix.mul_assoc]
  rw [Commute, SemiconjBy, e1, h3.eq, ← e2]

end LocalOn


/-! ### The ordered norm on the groups -/

/-- The operators that act as the identity on the group `g`. -/
def offAlg (g : G) : Subalgebra ℂ (GOp R) := Subalgebra.centralizer ℂ (Set.range (site g))

theorem mem_offAlg {g : G} {O : GOp R} :
    O ∈ offAlg g ↔ ∀ u : Matrix (R g) (R g) ℂ, Commute O (site g u) := by
  rw [offAlg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h u; exact (h _ ⟨u, rfl⟩).symm
  · rintro h _ ⟨u, rfl⟩; exact (h u).symm

theorem LocalOn.mem_offAlg {Z : Finset G} {O : GOp R} (h : LocalOn Z O) {g : G} (hg : g ∉ Z) :
    O ∈ offAlg g := BufferDecay.mem_offAlg.mpr (h g hg)

theorem site_mem_offAlg {g h : G} (hgh : g ≠ h) (u : Matrix (R g) (R g) ℂ) :
    site g u ∈ offAlg (R := R) h :=
  BufferDecay.mem_offAlg.mpr fun v => site_commute hgh u v

theorem conjTranspose_mem_offAlg {g : G} {O : GOp R} (h : O ∈ offAlg g) : Oᴴ ∈ offAlg g := by
  rw [mem_offAlg] at *
  intro u
  have h1 := congrArg conjTranspose (h uᴴ).eq
  rw [conjTranspose_mul, conjTranspose_mul, site_conjTranspose, conjTranspose_conjTranspose] at h1
  exact h1.symm

theorem tens_mem_offAlg {g : G} {U : ∀ g, Matrix (R g) (R g) ℂ} (hU : U g = 1) :
    tens U ∈ offAlg g :=
  (LocalOn.tens (Z := {g}ᶜ) fun h hh => by
    have : h = g := by simpa using hh
    rw [this, hU]).mem_offAlg (by simp)

omit [DecidableEq G] [∀ g, Fintype (R g)] in
theorem single_eq_tens (x y : ∀ g, R g) :
    (single x y 1 : GOp R) = tens fun g => single (x g) (y g) 1 := by
  ext i j
  simp only [tens_apply, single_apply, Fintype.prod_ite_zero, prod_const_one, funext_iff, forall_and]

variable {a₀ c₀ : G}

/-- Every operator is a finite sum of ordered products of operators off `c₀` and operators off `a₀`. -/
theorem orderedSpan_groups (hac : a₀ ≠ c₀) : OrderedSpan (offAlg (R := R) c₀) (offAlg a₀) := by
  intro W
  let U : (∀ g, R g) × (∀ g, R g) → ∀ g, Matrix (R g) (R g) ℂ := fun p g => single (p.1 g) (p.2 g) 1
  refine ⟨_, (∀ g, R g) × (∀ g, R g), inferInstance,
    fun p => W p.1 p.2 • tens (Function.update (U p) c₀ 1), fun p => site c₀ (U p c₀),
    fun p => Subalgebra.smul_mem _ (tens_mem_offAlg (by simp)) _,
    fun p => site_mem_offAlg hac.symm _, ?_, rfl⟩
  have h : ∀ p : (∀ g, R g) × (∀ g, R g), W p.1 p.2 • tens (Function.update (U p) c₀ 1) *
      site c₀ (U p c₀) = W p.1 p.2 • single p.1 p.2 (1 : ℂ) := fun p => by
    rw [Matrix.smul_mul, ← tens_eq_mul_site, single_eq_tens]
  rw [sum_congr rfl fun p _ => h p, Fintype.sum_prod_type]
  conv_lhs => rw [matrix_eq_sum_single W]
  simp

/-- The ordered norm (125), when `A` is the group `a₀` and `C` is the group `c₀`. -/
def gnu (a₀ c₀ : G) (W : GOp R) : ℝ := orderedNorm (offAlg c₀) (offAlg a₀) W

section Gnu
variable (hac : a₀ ≠ c₀) {W : GOp R}
include hac

/-- Left multiplication by a contraction off `C` does not increase the ordered norm. -/
theorem gnu_mul_left_le {X : GOp R} (hX : X ∈ offAlg c₀) (h1 : ‖X‖ ≤ 1) (W : GOp R) :
    gnu a₀ c₀ (X * W) ≤ gnu a₀ c₀ W :=
  (orderedNorm_mul_left_le (orderedSpan_groups hac) hX W).trans
    (mul_le_of_le_one_left (orderedNorm_nonneg _ _ _) h1)

/-- The ordered norm is invariant under left multiplication by product unitaries. -/
theorem gnu_tens_mul_le {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) (W : GOp R) :
    gnu a₀ c₀ (tens U * W) ≤ gnu a₀ c₀ W := by
  have h1 : ∀ g, Function.update U c₀ 1 g ∈ unitary (Matrix (R g) (R g) ℂ) := fun g => by
    rcases eq_or_ne g c₀ with rfl | hg
    · simp
    · simpa [hg] using hU g
  rw [tens_eq_mul_site c₀, Matrix.mul_assoc]
  refine (gnu_mul_left_le hac (tens_mem_offAlg (by simp))
    (PressureIntegral.norm_unitary_le (tens_mem_unitary h1)) _).trans ?_
  refine (orderedNorm_comm_mul_left_le (orderedSpan_groups hac) (site_mem_offAlg hac.symm _)
    (fun L hL => ((mem_offAlg.mp hL _).eq).symm) W).trans ?_
  exact mul_le_of_le_one_left (orderedNorm_nonneg _ _ _)
    (PressureIntegral.norm_unitary_le (site_mem_unitary c₀ (hU c₀)))

omit hac in
theorem gnu_nonneg (W : GOp R) : 0 ≤ gnu a₀ c₀ W := orderedNorm_nonneg _ _ _

theorem gnu_add_le (W W' : GOp R) : gnu a₀ c₀ (W + W') ≤ gnu a₀ c₀ W + gnu a₀ c₀ W' :=
  orderedNorm_add_le (orderedSpan_groups hac) W W'

theorem gnu_smul (c : ℂ) (W : GOp R) : gnu a₀ c₀ (c • W) = ‖c‖ * gnu a₀ c₀ W :=
  orderedNorm_smul (orderedSpan_groups hac) c W

theorem gnu_neg (W : GOp R) : gnu a₀ c₀ (-W) = gnu a₀ c₀ W := by
  rw [← neg_one_smul ℂ W, gnu_smul hac]; simp

theorem gnu_sub_le (W W' : GOp R) : gnu a₀ c₀ (W - W') ≤ gnu a₀ c₀ W + gnu a₀ c₀ W' := by
  rw [sub_eq_add_neg, ← gnu_neg hac W']; exact gnu_add_le hac _ _

theorem gnu_sum_le {J : Type*} (s : Finset J) (f : J → GOp R) :
    gnu a₀ c₀ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, gnu a₀ c₀ (f j) :=
  orderedNorm_sum_le (orderedSpan_groups hac) s f

theorem continuous_gnu : Continuous (gnu (R := R) a₀ c₀) :=
  continuous_orderedNorm (orderedSpan_groups hac)

omit hac in
theorem gnu_right_le_one {V : GOp R} (hV : V ∈ offAlg a₀) (h1 : ‖V‖ ≤ 1) : gnu a₀ c₀ V ≤ 1 := by
  have h := orderedNorm_mul_le (one_mem (offAlg (R := R) c₀)) hV
  rw [Matrix.one_mul] at h
  exact h.trans (mul_le_one₀ (PressureIntegral.norm_unitary_le (one_mem _)) (norm_nonneg _) h1)

end Gnu

/-! ### Expansions in product unitaries -/

/-- The part of `π(O) ≤ c` that is used: a linear image of `O` has ordered norm at most `c b` if the
images of all product unitaries on `Z` have ordered norm at most `b`. -/
def PiLe (a₀ c₀ : G) (Z : Finset G) (O : GOp R) (c : ℝ) : Prop :=
  ∀ (T : GOp R →ₗ[ℂ] GOp R) (b : ℝ), (∀ U, IsProd Z U → gnu a₀ c₀ (T (tens U)) ≤ b) →
    gnu a₀ c₀ (T O) ≤ c * b

namespace PiLe
variable {Z : Finset G} {O O' : GOp R} {c c' : ℝ}

theorem tens {U : ∀ g, Matrix (R g) (R g) ℂ} (hU : IsProd Z U) :
    PiLe a₀ c₀ Z (BufferDecay.tens U) 1 := fun _ _ h => (h U hU).trans_eq (one_mul _).symm

theorem nonneg_of {T : GOp R →ₗ[ℂ] GOp R} {b : ℝ}
    (h : ∀ U, IsProd Z U → gnu a₀ c₀ (T (BufferDecay.tens U)) ≤ b) : 0 ≤ b :=
  (gnu_nonneg _).trans (h 1 (isProd_one Z))

theorem mono (h : PiLe a₀ c₀ Z O c) (hc : c ≤ c') : PiLe a₀ c₀ Z O c' := fun T b hb =>
  (h T b hb).trans (mul_le_mul_of_nonneg_right hc (nonneg_of hb))

theorem mul (h : PiLe a₀ c₀ Z O c) (h' : PiLe a₀ c₀ Z O' c') : PiLe a₀ c₀ Z (O * O') (c * c') := by
  intro T b hb
  have h1 := h (T ∘ₗ LinearMap.mulRight ℂ O') (c' * b) fun U hU => by
    have h2 := h' (T ∘ₗ LinearMap.mulLeft ℂ (BufferDecay.tens U)) b fun W hW => by
      simpa [← tens_mul] using hb (U * W) (hU.mul hW)
    simpa using h2
  simpa [mul_assoc] using h1

/-- Conjugation by a product unitary on any set of groups. -/
theorem conj (h : PiLe a₀ c₀ Z O c) {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) :
    PiLe a₀ c₀ Z ((BufferDecay.tens U)ᴴ * O * BufferDecay.tens U) c := by
  intro T b hb
  have h1 := h (T ∘ₗ LinearMap.mulRight ℂ (BufferDecay.tens U) ∘ₗ
    LinearMap.mulLeft ℂ (BufferDecay.tens U)ᴴ) b fun W hW => by
      have h2 := hb (fun g => (U g)ᴴ * W g * U g) ⟨fun g => ?_, fun g hg => ?_⟩
      · have e : BufferDecay.tens (fun g => (U g)ᴴ * W g * U g) =
            (BufferDecay.tens U)ᴴ * BufferDecay.tens W * BufferDecay.tens U := by
          rw [tens_conjTranspose, ← tens_mul, ← tens_mul]; rfl
        simpa [e] using h2
      · exact mul_mem (mul_mem (Unitary.star_mem (hU g)) (hW.unit g)) (hU g)
      · rw [hW.one g hg, Matrix.mul_one]; exact Unitary.star_mul_self_of_mem (hU g)
  simpa using h1

variable (hac : a₀ ≠ c₀)
include hac

theorem zero : PiLe a₀ c₀ Z (0 : GOp R) 0 := fun T b _ => by
  have := gnu_smul hac (R := R) 0 0
  simp only [zero_smul, norm_zero, zero_mul] at this
  simp [this]

theorem add (h : PiLe a₀ c₀ Z O c) (h' : PiLe a₀ c₀ Z O' c') : PiLe a₀ c₀ Z (O + O') (c + c') :=
  fun T b hb => by
    rw [map_add, add_mul]
    exact (gnu_add_le hac _ _).trans (add_le_add (h T b hb) (h' T b hb))

theorem smul (h : PiLe a₀ c₀ Z O c) (a : ℂ) : PiLe a₀ c₀ Z (a • O) (‖a‖ * c) := fun T b hb => by
  rw [map_smul, gnu_smul hac, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h T b hb) (norm_nonneg _)

theorem neg (h : PiLe a₀ c₀ Z O c) : PiLe a₀ c₀ Z (-O) c := by
  simpa using h.smul hac (-1)

theorem sub (h : PiLe a₀ c₀ Z O c) (h' : PiLe a₀ c₀ Z O' c') : PiLe a₀ c₀ Z (O - O') (c + c') := by
  rw [sub_eq_add_neg]; exact h.add hac (h'.neg hac)

theorem sum {J : Type*} (s : Finset J) {f : J → GOp R} {d : J → ℝ}
    (h : ∀ j ∈ s, PiLe a₀ c₀ Z (f j) (d j)) : PiLe a₀ c₀ Z (∑ j ∈ s, f j) (∑ j ∈ s, d j) :=
  fun T b hb => by
    rw [map_sum, sum_mul]
    exact (gnu_sum_le hac _ _).trans (sum_le_sum fun j hj => h j hj T b hb)

omit hac in
theorem pow (h : PiLe a₀ c₀ Z O c) (n : ℕ) : PiLe a₀ c₀ Z (O ^ n) (c ^ n) := by
  induction n with
  | zero =>
    have := PiLe.tens (a₀ := a₀) (c₀ := c₀) (isProd_one (R := R) Z)
    rwa [tens_one] at this
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- **Eq. (137).** -/
theorem exp_sub_one (h : PiLe a₀ c₀ Z O c) (hc : 0 ≤ c) :
    PiLe a₀ c₀ Z (NormedSpace.exp O - 1) (Real.exp c - 1) := by
  have h1 : ∀ n : ℕ, PiLe a₀ c₀ Z (∑ i ∈ range (n + 1), ((i.factorial : ℂ)⁻¹) • O ^ i - 1)
      (Real.exp c - 1) := by
    intro n
    rw [sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    refine (PiLe.sum hac (range n) fun i _ => (h.pow (i + 1)).smul hac _).mono ?_
    have h2 := Real.sum_le_exp_of_nonneg hc (n + 1)
    rw [sum_range_succ'] at h2
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    have e : ∑ i ∈ range n, ‖(((i + 1).factorial : ℂ)⁻¹)‖ * c ^ (i + 1) =
        ∑ i ∈ range n, c ^ (i + 1) / ((i + 1).factorial : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rw [e]; linarith
  intro T b hb
  have h2 : Filter.Tendsto (fun n : ℕ => ∑ i ∈ range (n + 1), ((i.factorial : ℂ)⁻¹) • O ^ i - 1)
      Filter.atTop (nhds (NormedSpace.exp O - 1)) := by
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) O).tendsto_sum_nat
    exact (h3.comp (Filter.tendsto_add_atTop_nat 1)).sub_const 1
  have h4 : Continuous fun O : GOp R => gnu a₀ c₀ (T O) :=
    (continuous_gnu hac).comp (LinearMap.continuous_of_finiteDimensional T)
  exact le_of_tendsto' ((h4.tendsto _).comp h2) fun n => h1 n T b hb

end PiLe

/-! ### Suffixes of the evolution on `BC` -/

/-- The operator that replaces the commutator of Eq. (140), see the header of this file. Here `V'` is the
part of the suffix `V` that does not meet `C`, and `V' O V'ᴴ` is what `O` becomes when it is moved to the left
of `V`, up to this error. -/
def defect (V V' O : GOp R) : GOp R := V * O - V' * O * V'ᴴ * V

/-- `O ↦ defect V V' O * X` as a linear map. -/
def defectMap (V V' X : GOp R) : GOp R →ₗ[ℂ] GOp R :=
  LinearMap.mulRight ℂ X ∘ₗ (LinearMap.mulLeft ℂ V -
    LinearMap.mulRight ℂ (V'ᴴ * V) ∘ₗ LinearMap.mulLeft ℂ V')

theorem defectMap_apply (V V' X O : GOp R) : defectMap V V' X O = defect V V' O * X := by
  simp [defectMap, defect, Matrix.mul_assoc]

theorem defect_one {V V' : GOp R} (h : V' ∈ unitary (GOp R)) : defect V V' 1 = 0 := by
  have h1 : V' * V'ᴴ = 1 := Unitary.mul_star_self_of_mem h
  rw [defect, Matrix.mul_one, Matrix.mul_one, h1, Matrix.one_mul, sub_self]

theorem defect_mul {V V' : GOp R} (h : V' ∈ unitary (GOp R)) (O O' : GOp R) :
    defect V V' (O * O') = defect V V' O * O' + V' * O * V'ᴴ * defect V V' O' := by
  have h1 : ∀ Y : GOp R, V'ᴴ * (V' * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, show V'ᴴ * V' = 1 from Unitary.star_mul_self_of_mem h, Matrix.one_mul]
  simp only [defect, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h1]
  abel

/-- The supremum over the suffixes in Eq. (138), as an upper bound `N`. -/
def Dom (a₀ c₀ : G) (𝒱 : Set (GOp R × GOp R)) (X : GOp R) (N : ℝ) : Prop :=
  0 ≤ N ∧ ∀ p ∈ 𝒱, gnu a₀ c₀ (p.1 * X) ≤ N

/-- A class of suffixes `V`, each with its part `V'` that does not meet `C`, and weights `w` with the
property (140) for the operator `defect`. -/
structure Suffixes (a₀ c₀ : G) (𝒱 : Set (GOp R × GOp R)) (w : G → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  unit : ∀ p ∈ 𝒱, p.1 ∈ unitary (GOp R)
  unit' : ∀ p ∈ 𝒱, p.2 ∈ unitary (GOp R)
  right : ∀ p ∈ 𝒱, p.1 ∈ offAlg a₀
  right' : ∀ p ∈ 𝒱, p.2 ∈ offAlg a₀
  left' : ∀ p ∈ 𝒱, p.2 ∈ offAlg c₀
  conj : ∀ p ∈ 𝒱, ∀ U : ∀ g, Matrix (R g) (R g) ℂ, (∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) →
    ((tens U)ᴴ * p.1 * tens U, (tens U)ᴴ * p.2 * tens U) ∈ 𝒱
  weight : ∀ p ∈ 𝒱, ∀ i, i ≠ c₀ → ∀ u ∈ unitary (Matrix (R i) (R i) ℂ), ∀ X N, Dom a₀ c₀ 𝒱 X N →
    gnu a₀ c₀ (defect p.1 p.2 (site i u) * X) ≤ 2 * w i * N

/-- The empty suffix, with weights zero. -/
theorem suffixes_empty (hac : a₀ ≠ c₀) :
    Suffixes (R := R) a₀ c₀ {((1 : GOp R), (1 : GOp R))} fun _ => 0 where
  nonneg _ := le_rfl
  unit := by rintro _ rfl; exact one_mem _
  unit' := by rintro _ rfl; exact one_mem _
  right := by rintro _ rfl; exact one_mem _
  right' := by rintro _ rfl; exact one_mem _
  left' := by rintro _ rfl; exact one_mem _
  conj := by
    rintro _ rfl U hU
    have h : (tens U)ᴴ * tens U = 1 := Unitary.star_mul_self_of_mem (tens_mem_unitary hU)
    simp [h]
  weight := by
    rintro _ rfl i - u - X N -
    have h := gnu_smul hac (R := R) 0 0
    simp only [zero_smul, norm_zero, zero_mul] at h
    simp [defect, h]

namespace Suffixes
variable {𝒱 : Set (GOp R × GOp R)} {w : G → ℝ} {X : GOp R} {N : ℝ} {Z : Finset G}
variable (hac : a₀ ≠ c₀) (h : Suffixes a₀ c₀ 𝒱 w)
include hac h

/-- `ν_j` is invariant under left multiplication by product unitaries. -/
theorem dom_tens (hX : Dom a₀ c₀ 𝒱 X N) {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) : Dom a₀ c₀ 𝒱 (tens U * X) N := by
  refine ⟨hX.1, fun p hp => ?_⟩
  have e : p.1 * (tens U * X) = tens U * ((tens U)ᴴ * p.1 * tens U * X) := by
    have h1 : tens U * (tens U)ᴴ = 1 := Unitary.mul_star_self_of_mem (tens_mem_unitary hU)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2 : gnu a₀ c₀ ((tens U)ᴴ * p.1 * tens U * X) ≤ N :=
    hX.2 ((tens U)ᴴ * p.1 * tens U, (tens U)ᴴ * p.2 * tens U) (h.conj p hp U hU)
  rw [e]
  exact (gnu_tens_mul_le hac hU _).trans h2

/-- **Eq. (139).** -/
theorem dom_piLe (hX : Dom a₀ c₀ 𝒱 X N) {O : GOp R} {c : ℝ} (hc : 0 ≤ c) (hO : PiLe a₀ c₀ Z O c) :
    Dom a₀ c₀ 𝒱 (O * X) (c * N) := by
  refine ⟨mul_nonneg hc hX.1, fun p hp => ?_⟩
  have h1 := hO (LinearMap.mulLeft ℂ p.1 ∘ₗ LinearMap.mulRight ℂ X) N fun U hU => by
    simpa using (h.dom_tens hac hX hU.unit).2 p hp
  simpa using h1

/-- The commutator product rule for product unitaries. -/
theorem defect_tens_le {p : GOp R × GOp R} (hp : p ∈ 𝒱) (hZ : c₀ ∉ Z) :
    ∀ {U : ∀ g, Matrix (R g) (R g) ℂ} {X : GOp R}, IsProd Z U → Dom a₀ c₀ 𝒱 X N →
      gnu a₀ c₀ (defect p.1 p.2 (tens U) * X) ≤ 2 * (∑ i ∈ Z, w i) * N := by
  induction Z using Finset.induction_on with
  | empty =>
    intro U X hU hX
    have e : U = 1 := funext fun g => hU.one g (notMem_empty g)
    have h1 := gnu_smul hac (R := R) 0 0
    simp only [zero_smul, norm_zero, zero_mul] at h1
    rw [e, tens_one, defect_one (h.unit' p hp), Matrix.zero_mul, h1]
    simp
  | insert i Z hi ih =>
    intro U X hU hX
    have hZ' : c₀ ∉ Z := fun h' => hZ (mem_insert_of_mem h')
    have hic : i ≠ c₀ := fun h' => hZ (h' ▸ mem_insert_self i Z)
    have hU' : IsProd Z (Function.update U i 1) := by
      refine ⟨fun g => ?_, fun g hg => ?_⟩
      · rcases eq_or_ne g i with rfl | hgi
        · simp
        · simpa [hgi] using hU.unit g
      · rcases eq_or_ne g i with rfl | hgi
        · simp
        · simpa [hgi] using hU.one g (by simp [hgi, hg])
    have h1 := h.weight p hp i hic (U i) (hU.unit i) _ N (h.dom_tens hac hX hU'.unit)
    have h2 := ih hZ' hU' hX
    have hV := h.unit' p hp
    have h3 : gnu a₀ c₀ (p.2 * site i (U i) * p.2ᴴ * (defect p.1 p.2 (tens (Function.update U i 1)) * X)) ≤
        gnu a₀ c₀ (defect p.1 p.2 (tens (Function.update U i 1)) * X) := by
      refine gnu_mul_left_le hac (mul_mem (mul_mem (h.left' p hp) (site_mem_offAlg hic _))
        (conjTranspose_mem_offAlg (h.left' p hp))) (PressureIntegral.norm_unitary_le ?_) _
      exact mul_mem (mul_mem hV (site_mem_unitary i (hU.unit i))) (Unitary.star_mem hV)
    rw [tens_eq_site_mul i U, defect_mul hV, Matrix.add_mul, sum_insert hi]
    refine (gnu_add_le hac _ _).trans ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ (defect p.1 p.2 _) X]
    have := add_le_add h1 (h3.trans h2)
    refine this.trans_eq ?_
    ring

/-- **Eq. (141).** -/
theorem defect_piLe {p : GOp R × GOp R} (hp : p ∈ 𝒱) (hZ : c₀ ∉ Z) (hX : Dom a₀ c₀ 𝒱 X N) {O : GOp R}
    {c : ℝ} (hO : PiLe a₀ c₀ Z O c) :
    gnu a₀ c₀ (defect p.1 p.2 O * X) ≤ c * (2 * (∑ i ∈ Z, w i) * N) := by
  have h1 := hO (defectMap p.1 p.2 X) (2 * (∑ i ∈ Z, w i) * N) fun U hU => by
    rw [defectMap_apply]; exact h.defect_tens_le hac hp hZ hU hX
  rwa [defectMap_apply] at h1

omit hac in
/-- Weights can be increased. -/
theorem mono {w' : G → ℝ} (hw : ∀ i, w i ≤ w' i) : Suffixes a₀ c₀ 𝒱 w' where
  nonneg i := (h.nonneg i).trans (hw i)
  unit := h.unit
  unit' := h.unit'
  right := h.right
  right' := h.right'
  left' := h.left'
  conj := h.conj
  weight p hp i hi u hu X N hX := (h.weight p hp i hi u hu X N hX).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw i) zero_le_two) hX.1)

/-- Weights can be capped at one by the triangle inequality. -/
theorem cap : Suffixes a₀ c₀ 𝒱 fun i => min 1 (w i) where
  nonneg i := le_min zero_le_one (h.nonneg i)
  unit := h.unit
  unit' := h.unit'
  right := h.right
  right' := h.right'
  left' := h.left'
  conj := h.conj
  weight p hp i hi u hu X N hX := by
    have h1 : gnu a₀ c₀ (defect p.1 p.2 (site i u) * X) ≤ 2 * 1 * N := by
      have hV := h.unit' p hp
      have h2 := (h.dom_tens hac hX (isProd_mulSingle (mem_singleton_self i) hu).unit).2 p hp
      have h3 : gnu a₀ c₀ (p.2 * site i u * p.2ᴴ * (p.1 * X)) ≤ gnu a₀ c₀ (p.1 * X) := by
        refine gnu_mul_left_le hac (mul_mem (mul_mem (h.left' p hp) (site_mem_offAlg hi _))
          (conjTranspose_mem_offAlg (h.left' p hp))) (PressureIntegral.norm_unitary_le ?_) _
        exact mul_mem (mul_mem hV (site_mem_unitary i hu)) (Unitary.star_mem hV)
      have e : defect p.1 p.2 (site i u) * X = p.1 * (tens (Pi.mulSingle i u) * X) -
          p.2 * site i u * p.2ᴴ * (p.1 * X) := by
        rw [defect, Matrix.sub_mul]
        simp only [Matrix.mul_assoc, site]
      rw [e]
      refine (gnu_sub_le hac _ _).trans ?_
      linarith [hX.2 p hp]
    rcases le_total 1 (w i) with h4 | h4
    · rw [min_eq_left h4]; exact h1
    · rw [min_eq_right h4]; exact h.weight p hp i hi u hu X N hX

end Suffixes

/-! ### Extending the suffix by one gate -/

/-- A unitary on `Z` that is close to the identity in the sense of Eq. (137). -/
structure IsGate (a₀ c₀ : G) (Z : Finset G) (d : ℝ) (g : GOp R) : Prop where
  unit : g ∈ unitary (GOp R)
  supp : LocalOn Z g
  near : PiLe a₀ c₀ Z (g - 1) d
  near' : PiLe a₀ c₀ Z (gᴴ - 1) d

/-- The suffixes `V g`, for `V` in the class `𝒱` and all gates `g` on `Z` that satisfy the same bound.
Gates that meet `C` are omitted in the second component. -/
def extend (a₀ c₀ : G) (Z : Finset G) (d : ℝ) (𝒱 : Set (GOp R × GOp R)) : Set (GOp R × GOp R) :=
  {p | ∃ q ∈ 𝒱, ∃ g, IsGate a₀ c₀ Z d g ∧ p = (q.1 * g, if c₀ ∈ Z then q.2 else q.2 * g)}

/-- Weights with the value one on `C`. -/
def hat (c₀ : G) (w : G → ℝ) (i : G) : ℝ := if i = c₀ then 1 else w i

section Gates
variable {Z : Finset G} {d : ℝ} {g : GOp R} (hac : a₀ ≠ c₀)
include hac

theorem isGate_one (hd : 0 ≤ d) : IsGate a₀ c₀ Z d (1 : GOp R) where
  unit := one_mem _
  supp := fun _ _ _ => Commute.one_left _
  near := by rw [sub_self]; exact (PiLe.zero hac).mono hd
  near' := by rw [conjTranspose_one, sub_self]; exact (PiLe.zero hac).mono hd

omit hac in
theorem IsGate.conj (hg : IsGate a₀ c₀ Z d g) {U : ∀ g, Matrix (R g) (R g) ℂ}
    (hU : ∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) :
    IsGate a₀ c₀ Z d ((tens U)ᴴ * g * tens U) := by
  have h1 : (tens U)ᴴ * tens U = 1 := Unitary.star_mul_self_of_mem (tens_mem_unitary hU)
  refine ⟨mul_mem (mul_mem (Unitary.star_mem (tens_mem_unitary hU)) hg.unit) (tens_mem_unitary hU),
    hg.supp.conj hU, ?_, ?_⟩
  · have := hg.near.conj hU
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1] at this
  · have := hg.near'.conj hU
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1] at this
    simpa [Matrix.mul_assoc] using this

/-- **Eq. (142)**: conjugation of a single-group unitary by a gate. -/
theorem IsGate.piLe_conj_sub (hg : IsGate a₀ c₀ Z d g) {i : G} (hi : i ∈ Z)
    {u : Matrix (R i) (R i) ℂ} (hu : u ∈ unitary (Matrix (R i) (R i) ℂ)) :
    PiLe a₀ c₀ Z (g * site i u * gᴴ - site i u) (2 * d + d ^ 2) := by
  have hO : PiLe a₀ c₀ Z (site i u) 1 := PiLe.tens (isProd_mulSingle hi hu)
  have e : g * site i u * gᴴ - site i u =
      (g - 1) * site i u * (gᴴ - 1) + (g - 1) * site i u + site i u * (gᴴ - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  refine ((((hg.near.mul hO).mul hg.near').add hac (hg.near.mul hO)).add hac
    (hO.mul hg.near')).mono (le_of_eq ?_)
  ring

/-- **Eq. (143)**: the commutator of a gate with a single-group unitary. -/
theorem IsGate.piLe_commutator (hg : IsGate a₀ c₀ Z d g) {i : G} (hi : i ∈ Z)
    {u : Matrix (R i) (R i) ℂ} (hu : u ∈ unitary (Matrix (R i) (R i) ℂ)) :
    PiLe a₀ c₀ Z (g * site i u - site i u * g) (2 * d) := by
  have hO : PiLe a₀ c₀ Z (site i u) 1 := PiLe.tens (isProd_mulSingle hi hu)
  have e : g * site i u - site i u * g = (g - 1) * site i u - site i u * (g - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  exact ((hg.near.mul hO).sub hac (hO.mul hg.near)).mono (le_of_eq (by ring))

variable {𝒱 : Set (GOp R × GOp R)} {w : G → ℝ} {X : GOp R} {N : ℝ}

omit hac in
theorem Dom.gate (hX : Dom a₀ c₀ (extend a₀ c₀ Z d 𝒱) X N) (hg : IsGate a₀ c₀ Z d g) :
    Dom a₀ c₀ 𝒱 (g * X) N :=
  ⟨hX.1, fun q hq => by
    rw [← Matrix.mul_assoc]
    exact hX.2 (q.1 * g, if c₀ ∈ Z then q.2 else q.2 * g) ⟨q, hq, g, hg, rfl⟩⟩

theorem Dom.of_extend (hX : Dom a₀ c₀ (extend a₀ c₀ Z d 𝒱) X N) (hd : 0 ≤ d) : Dom a₀ c₀ 𝒱 X N := by
  simpa using hX.gate (isGate_one hac hd)

/-- The update of the weights when the suffix is extended by a gate that does not meet `A`. -/
theorem Suffixes.extend (h : Suffixes a₀ c₀ 𝒱 w) (ha : a₀ ∉ Z) (hd : 0 ≤ d) :
    Suffixes a₀ c₀ (BufferDecay.extend a₀ c₀ Z d 𝒱)
      fun i => w i + if i ∈ Z then (2 * d + d ^ 2) * ∑ l ∈ Z, hat c₀ w l else 0 := by
  have hhat : ∀ l, 0 ≤ hat c₀ w l := fun l => by
    unfold hat; split_ifs; exacts [zero_le_one, h.nonneg l]
  have hsum : 0 ≤ ∑ l ∈ Z, hat c₀ w l := sum_nonneg fun l _ => hhat l
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine add_nonneg (h.nonneg i) ?_
    split_ifs; exacts [by positivity, le_rfl]
  · rintro _ ⟨q, hq, g, hg, rfl⟩; exact mul_mem (h.unit q hq) hg.unit
  · rintro _ ⟨q, hq, g, hg, rfl⟩
    dsimp only
    split_ifs; exacts [h.unit' q hq, mul_mem (h.unit' q hq) hg.unit]
  · rintro _ ⟨q, hq, g, hg, rfl⟩; exact mul_mem (h.right q hq) (hg.supp.mem_offAlg ha)
  · rintro _ ⟨q, hq, g, hg, rfl⟩
    dsimp only
    split_ifs; exacts [h.right' q hq, mul_mem (h.right' q hq) (hg.supp.mem_offAlg ha)]
  · rintro _ ⟨q, hq, g, hg, rfl⟩
    dsimp only
    split_ifs with hc
    exacts [h.left' q hq, mul_mem (h.left' q hq) (hg.supp.mem_offAlg hc)]
  · rintro _ ⟨q, hq, g, hg, rfl⟩ U hU
    have h1 : ∀ Y : GOp R, tens U * ((tens U)ᴴ * Y) = Y := fun Y => by
      rw [← Matrix.mul_assoc, show tens U * (tens U)ᴴ = 1 from
        Unitary.mul_star_self_of_mem (tens_mem_unitary hU), Matrix.one_mul]
    refine ⟨_, h.conj q hq U hU, _, hg.conj hU, ?_⟩
    dsimp only
    split_ifs <;> simp only [Matrix.mul_assoc, h1]
  · rintro _ ⟨q, hq, g, hg, rfl⟩ i hi u hu X N hX
    have hX1 := hX.gate hg
    have hX0 := hX.of_extend hac hd
    have hw := h.weight q hq i hi u hu (g * X) N hX1
    have hgg : gᴴ * g = 1 := Unitary.star_mul_self_of_mem hg.unit
    have hgg' : g * gᴴ = 1 := Unitary.mul_star_self_of_mem hg.unit
    dsimp only
    by_cases hc : c₀ ∈ Z
    · -- the gate meets `C`
      rw [if_pos hc]
      have e : BufferDecay.defect (q.1 * g) q.2 (site i u) * X =
          q.1 * ((g * site i u - site i u * g) * X) + BufferDecay.defect q.1 q.2 (site i u) * (g * X) := by
        simp only [defect, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      rw [e]
      by_cases hiZ : i ∈ Z
      · rw [if_pos hiZ]
        have h2 := (h.dom_piLe hac hX0 (by positivity) (hg.piLe_commutator hac hiZ hu)).2 q hq
        have h3 : 1 ≤ ∑ l ∈ Z, hat c₀ w l := by
          have := single_le_sum (f := hat c₀ w) (fun l _ => hhat l) hc
          rwa [hat, if_pos rfl] at this
        refine (gnu_add_le hac _ _).trans ((add_le_add h2 hw).trans ?_)
        have h4 : d ≤ (2 * d + d ^ 2) * ∑ l ∈ Z, hat c₀ w l :=
          calc d ≤ (2 * d + d ^ 2) * 1 := by nlinarith [sq_nonneg d]
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h4 hX.1]
      · rw [if_neg hiZ, add_zero, (hg.supp i hiZ u).eq, sub_self, Matrix.zero_mul, Matrix.mul_zero,
          zero_add]
        exact hw
    · -- the gate lies in `B`
      rw [if_neg hc]
      have e : ∀ O : GOp R, BufferDecay.defect (q.1 * g) (q.2 * g) O * X =
          BufferDecay.defect q.1 q.2 (g * O * gᴴ) * (g * X) := fun O => by
        have h1 : ∀ Y : GOp R, gᴴ * (g * Y) = Y := fun Y => by
          rw [← Matrix.mul_assoc, hgg, Matrix.one_mul]
        simp only [defect, Matrix.sub_mul, Matrix.mul_assoc, conjTranspose_mul, h1]
      rw [e]
      by_cases hiZ : i ∈ Z
      · rw [if_pos hiZ]
        have h2 := h.defect_piLe hac hq hc hX1 (hg.piLe_conj_sub hac hiZ hu)
        have h3 : ∑ l ∈ Z, hat c₀ w l = ∑ l ∈ Z, w l :=
          sum_congr rfl fun l hl => if_neg fun e : l = c₀ => hc (e ▸ hl)
        have e2 : BufferDecay.defect q.1 q.2 (g * site i u * gᴴ) * (g * X) =
            BufferDecay.defect q.1 q.2 (site i u) * (g * X) +
              BufferDecay.defect q.1 q.2 (g * site i u * gᴴ - site i u) * (g * X) := by
          rw [← defectMap_apply, ← defectMap_apply, ← defectMap_apply, ← map_add, add_sub_cancel]
        rw [e2, h3]
        refine (gnu_add_le hac _ _).trans ((add_le_add hw h2).trans (le_of_eq ?_))
        ring
      · rw [if_neg hiZ, add_zero, (hg.supp i hiZ u).eq, Matrix.mul_assoc, hgg', Matrix.mul_one]
        exact hw

/-- Moving a gate that meets `A` to the left of all suffixes. The first term is absorbed because the
moved gate acts on `AB`. -/
theorem Suffixes.dom_gate_of_left (h : Suffixes a₀ c₀ 𝒱 w) (hc : c₀ ∉ Z) (hd : 0 ≤ d)
    (hg : IsGate a₀ c₀ Z d g) (hX : Dom a₀ c₀ 𝒱 X N) :
    Dom a₀ c₀ 𝒱 (g * X) ((1 + 2 * d * ∑ i ∈ Z, w i) * N) := by
  have hs : 0 ≤ ∑ i ∈ Z, w i := sum_nonneg fun i _ => h.nonneg i
  refine ⟨mul_nonneg (by positivity) hX.1, fun p hp => ?_⟩
  have hV := h.unit' p hp
  have e : p.1 * (g * X) = p.2 * g * p.2ᴴ * (p.1 * X) + defect p.1 p.2 (g - 1) * X := by
    have h1 : defect p.1 p.2 g * X = defect p.1 p.2 (g - 1) * X := by
      rw [← defectMap_apply, ← defectMap_apply, map_sub, defectMap_apply _ _ _ 1, defect_one hV,
        Matrix.zero_mul, sub_zero]
    rw [← h1]
    simp only [defect, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h2 : gnu a₀ c₀ (p.2 * g * p.2ᴴ * (p.1 * X)) ≤ gnu a₀ c₀ (p.1 * X) := by
    refine gnu_mul_left_le hac (mul_mem (mul_mem (h.left' p hp) (hg.supp.mem_offAlg hc))
      (conjTranspose_mem_offAlg (h.left' p hp))) (PressureIntegral.norm_unitary_le ?_) _
    exact mul_mem (mul_mem hV hg.unit) (Unitary.star_mem hV)
  rw [e]
  refine (gnu_add_le hac _ _).trans ((add_le_add (h2.trans (hX.2 p hp))
    (h.defect_piLe hac hp hc hX hg.near)).trans (le_of_eq ?_))
  ring

end Gates

/-! ### The norm `π` -/

/-- The costs `∑ |a j|` of the finite expansions `O = ∑ a j • ⨂ g, U j g` in products of single-group
unitaries. -/
def prodCosts (O : GOp R) : Set ℝ :=
  {c | ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (U : J → ∀ g, Matrix (R g) (R g) ℂ),
    (∀ j g, U j g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ O = ∑ j, a j • tens (U j) ∧ c = ∑ j, ‖a j‖}

/-- The norm `π` of Section 9.3. -/
def piNorm (O : GOp R) : ℝ := sInf (prodCosts O)

omit [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tens_update_apply (U : ∀ g, Matrix (R g) (R g) ℂ) (g : G) (u : Matrix (R g) (R g) ℂ)
    (x y : ∀ g, R g) : tens (Function.update U g u) x y =
      u (x g) (y g) * ∏ h ∈ univ.erase g, U h (x h) (y h) := by
  rw [tens_apply, ← mul_prod_erase univ _ (mem_univ g), Function.update_self]
  congr 1
  exact prod_congr rfl fun h hh => by rw [Function.update_of_ne (ne_of_mem_erase hh)]

/-- `tens` as a linear function of one factor. -/
def tensAt (U : ∀ g, Matrix (R g) (R g) ℂ) (g : G) : Matrix (R g) (R g) ℂ →ₗ[ℂ] GOp R where
  toFun u := tens (Function.update U g u)
  map_add' u v := by ext x y; simp only [tens_update_apply, Matrix.add_apply]; ring
  map_smul' c u := by
    ext x y
    simp only [tens_update_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tensAt_apply (U : ∀ g, Matrix (R g) (R g) ℂ) (g : G) (u : Matrix (R g) (R g) ℂ) :
    tensAt U g u = tens (Function.update U g u) := rfl

omit [∀ g, Fintype (R g)] in
theorem site_eq_tensAt (g : G) (u : Matrix (R g) (R g) ℂ) : site g u = tensAt 1 g u := rfl

/-- Product operators are linear combinations of product unitaries. -/
theorem tens_mem_span (s : Finset G) : ∀ U : ∀ g, Matrix (R g) (R g) ℂ,
    (∀ g ∉ s, U g ∈ unitary (Matrix (R g) (R g) ℂ)) → tens U ∈ Submodule.span ℂ
      {O : GOp R | ∃ W : ∀ g, Matrix (R g) (R g) ℂ,
        (∀ g, W g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ O = tens W} := by
  induction s using Finset.induction_on with
  | empty => exact fun U hU => Submodule.subset_span ⟨U, fun g => hU g (notMem_empty g), rfl⟩
  | insert g s hg ih =>
    intro U hU
    letI : CStarAlgebra (Matrix (R g) (R g) ℂ) := {}
    have h1 : U g ∈ Submodule.span ℂ (unitary (Matrix (R g) (R g) ℂ) : Set (Matrix (R g) (R g) ℂ)) := by
      rw [CStarAlgebra.span_unitary]; trivial
    have h2 := Submodule.mem_map_of_mem (f := tensAt U g) h1
    rw [tensAt_apply, Function.update_eq_self, Submodule.map_span] at h2
    refine Submodule.span_le.mpr ?_ h2
    rintro _ ⟨u, hu, rfl⟩
    refine ih _ fun h hh => ?_
    rcases eq_or_ne h g with rfl | hgh
    · simpa using hu
    · simpa [hgh] using hU h (by simp [hgh, hh])

theorem prodCosts_nonempty (O : GOp R) : (prodCosts O).Nonempty := by
  have h : O ∈ Submodule.span ℂ {O : GOp R | ∃ W : ∀ g, Matrix (R g) (R g) ℂ,
      (∀ g, W g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ O = tens W} := by
    rw [matrix_eq_sum_single O]
    refine sum_mem fun x _ => sum_mem fun y _ => ?_
    have e : (single x y (O x y) : GOp R) = O x y • single x y 1 := by simp
    rw [e, single_eq_tens]
    exact Submodule.smul_mem _ _ (tens_mem_span univ _ fun g hg => absurd (mem_univ g) hg)
  obtain ⟨n, a, W, hW⟩ := Submodule.mem_span_set'.mp h
  choose U hU hU' using fun j => (W j).2
  exact ⟨_, Fin n, inferInstance, a, U, hU, by simp only [← hU']; exact hW.symm, rfl⟩

omit [DecidableEq G] in
theorem piNorm_nonneg (O : GOp R) : 0 ≤ piNorm O :=
  Real.sInf_nonneg fun _ h => by
    obtain ⟨J, _, a, U, -, -, rfl⟩ := h
    exact sum_nonneg fun j _ => norm_nonneg _

omit [DecidableEq G] in
theorem piNorm_le {J : Type} [Fintype J] {O : GOp R} (a : J → ℂ) (U : J → ∀ g, Matrix (R g) (R g) ℂ)
    (hU : ∀ j g, U j g ∈ unitary (Matrix (R g) (R g) ℂ)) (h : O = ∑ j, a j • tens (U j)) :
    piNorm O ≤ ∑ j, ‖a j‖ :=
  csInf_le ⟨0, fun _ h => by
    obtain ⟨J, _, a, U, -, -, rfl⟩ := h
    exact sum_nonneg fun j _ => norm_nonneg _⟩ ⟨J, inferInstance, a, U, hU, h, rfl⟩

/-- An expansion of a local operator can be restricted to its support, by taking a diagonal matrix
element in every other group. -/
theorem exists_local_expansion [∀ g, Nonempty (R g)] {J : Type} [Fintype J] {O : GOp R} {a : J → ℂ}
    {U : J → ∀ g, Matrix (R g) (R g) ℂ} (hU : ∀ j g, U j g ∈ unitary (Matrix (R g) (R g) ℂ))
    (hO : O = ∑ j, a j • tens (U j)) (s : Finset G) :
    (∀ g ∈ s, ∀ u : Matrix (R g) (R g) ℂ, Commute O (site g u)) →
    ∃ (a' : J → ℂ) (U' : J → ∀ g, Matrix (R g) (R g) ℂ),
      (∀ j g, U' j g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ (∀ j, ∀ g ∈ s, U' j g = 1) ∧
      O = ∑ j, a' j • tens (U' j) ∧ ∀ j, ‖a' j‖ ≤ ‖a j‖ := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨a, U, hU, fun _ g hg => absurd hg (notMem_empty g), hO, fun _ => le_rfl⟩
  | insert g s hg ih =>
    intro hc
    obtain ⟨a', U', h1, h2, h3, h4⟩ := ih fun h hh => hc h (mem_insert_of_mem hh)
    obtain ⟨x⟩ := (inferInstance : Nonempty (R g))
    have hO1 : O = ∑ w : R g, site g (single w x 1) * O * site g (single x w 1) := by
      have h5 : ∀ w : R g, site g (single w x 1) * O * site g (single x w 1) =
          O * site g (single w w 1) := fun w => by
        rw [← (hc g (mem_insert_self g s) _).eq, Matrix.mul_assoc, ← site_mul, single_mul_single_same,
          mul_one]
      rw [sum_congr rfl fun w _ => h5 w, ← Matrix.mul_sum]
      simp only [site_eq_tensAt]
      rw [← map_sum, sum_single_one, ← site_eq_tensAt, site_one, Matrix.mul_one]
    have h6 : ∀ j, ∑ w : R g, site g (single w x 1) * tens (U' j) * site g (single x w 1) =
        U' j g x x • tens (Function.update (U' j) g 1) := fun j => by
      have h7 : ∀ w : R g, site g (single w x 1) * tens (U' j) * site g (single x w 1) =
          tensAt (U' j) g (U' j g x x • single w w 1) := fun w => by
        rw [site, site, ← tens_mul, ← tens_mul, tensAt_apply]
        congr 1
        funext h
        rcases eq_or_ne h g with rfl | hh
        · simp [single_mul_mul_single]
        · simp [hh]
      rw [sum_congr rfl fun w _ => h7 w, ← map_sum, ← smul_sum, sum_single_one, map_smul, tensAt_apply]
    refine ⟨fun j => a' j * U' j g x x, fun j => Function.update (U' j) g 1, fun j h => ?_,
      fun j h hh => ?_, ?_, fun j => ?_⟩
    · rcases eq_or_ne h g with rfl | hgh
      · simp
      · simpa [hgh] using h1 j h
    · rcases eq_or_ne h g with rfl | hgh
      · simp
      · simpa [hgh] using h2 j h (mem_of_mem_insert_of_ne hh hgh)
    · conv_lhs => rw [hO1, h3]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_sum, h6, smul_smul]
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h4 j)
      exact (Gibbs.entry_le_norm _ _ _).trans (PressureIntegral.norm_unitary_le (h1 j g))

/-- The bound `π(O) ≤ c` for an operator on `Z`, in the form that is used. -/
theorem PiLe.of_piNorm [∀ g, Nonempty (R g)] (hac : a₀ ≠ c₀) {Z : Finset G} {O : GOp R} {c : ℝ}
    (hO : LocalOn Z O) (h : piNorm O ≤ c) : PiLe a₀ c₀ Z O c := by
  intro T b hb
  have hb0 : 0 ≤ b := PiLe.nonneg_of hb
  have key : ∀ c' ∈ prodCosts O, gnu a₀ c₀ (T O) ≤ c' * b := by
    rintro _ ⟨J, _, a, U, hU, e, rfl⟩
    obtain ⟨a', U', h1, h2, h3, h4⟩ := exists_local_expansion hU e Zᶜ
      fun g hg => hO g (mem_compl.mp hg)
    rw [h3, map_sum, sum_mul]
    refine (gnu_sum_le hac _ _).trans (sum_le_sum fun j _ => ?_)
    rw [map_smul, gnu_smul hac]
    exact mul_le_mul (h4 j) (hb (U' j) ⟨h1 j, fun g hg => h2 j g (mem_compl.mpr hg)⟩)
      (gnu_nonneg _) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hb0)
  rcases hb0.eq_or_lt with rfl | hb1
  · obtain ⟨c', hc'⟩ := prodCosts_nonempty O
    simpa using key c' hc'
  · rw [← div_le_iff₀ hb1]
    exact le_csInf (prodCosts_nonempty O) fun c' hc' => (div_le_iff₀ hb1).mpr (key c' hc')

/-- An operator on one group comes from that group. -/
theorem exists_eq_site [∀ g, Nonempty (R g)] {g : G} {O : GOp R} (hO : LocalOn {g} O) :
    ∃ u : Matrix (R g) (R g) ℂ, O = site g u := by
  obtain ⟨_, J, _, a, U, hU, e, -⟩ := prodCosts_nonempty O
  obtain ⟨a', U', -, h2, h3, -⟩ := exists_local_expansion hU e {g}ᶜ
    fun h hh => hO h (mem_compl.mp hh)
  refine ⟨∑ j, a' j • U' j g, ?_⟩
  rw [site_eq_tensAt, map_sum, h3]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, tensAt_apply]
  congr 2
  funext h
  rcases eq_or_ne h g with rfl | hh
  · simp
  · simp [hh, h2 j h (by simpa using hh)]

/-- Single-group unitaries are product unitaries, so they cost nothing. -/
theorem exists_isProd_of_unitary [∀ g, Nonempty (R g)] {g : G} {O : GOp R} (hO : LocalOn {g} O)
    (hU : O ∈ unitary (GOp R)) : ∃ U : ∀ g, Matrix (R g) (R g) ℂ,
      (∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ O = tens U := by
  obtain ⟨u, rfl⟩ := exists_eq_site hO
  refine ⟨Pi.mulSingle g u, (isProd_mulSingle (mem_singleton_self g) ?_).unit, rfl⟩
  -- `site g` is injective
  have hinj : ∀ v v' : Matrix (R g) (R g) ℂ, site g v = site g v' → v = v' := fun v v' h => by
    ext i j
    let x : ∀ g, R g := fun g => Classical.arbitrary (R g)
    have h1 := congrFun (congrFun h (Function.update x g i)) (Function.update x g j)
    simp only [site_eq_tensAt, tensAt_apply, tens_update_apply, Function.update_self] at h1
    have h2 : ∏ h ∈ univ.erase g, (1 : ∀ g, Matrix (R g) (R g) ℂ) h (Function.update x g i h)
        (Function.update x g j h) = 1 := prod_eq_one fun h hh => by
      rw [Function.update_of_ne (ne_of_mem_erase hh), Function.update_of_ne (ne_of_mem_erase hh)]
      simp
    rwa [h2, mul_one, mul_one] at h1
  have h1 := mem_unitaryGroup_iff.mp hU
  rw [star_eq_conjTranspose, site_conjTranspose, ← site_mul, ← site_one g] at h1
  exact mem_unitaryGroup_iff.mpr (hinj _ _ h1)

/-! ### One slice of the product formula -/

section Slice
variable {ι : Type*} {Sp : ι → Finset G} {d : ι → ℝ} {γ : ι → GOp R} (hac : a₀ ≠ c₀)

/-- The increments of the weights in one slice, if all weights stay below `ψ`. -/
def increment (a₀ c₀ : G) (Sp : ι → Finset G) (d : ι → ℝ) (ψ : G → ℝ) (i : G) (e : ι) : ℝ :=
  if i ∈ Sp e ∧ a₀ ∉ Sp e ∧ 2 ≤ #(Sp e) then (2 * d e + d e ^ 2) * ∑ l ∈ Sp e, hat c₀ ψ l else 0

/-- The cost of a gate that meets `A` and `B`. -/
def gateCost (a₀ : G) (Sp : ι → Finset G) (d : ι → ℝ) (ψ : G → ℝ) (e : ι) : ℝ :=
  if a₀ ∈ Sp e ∧ 2 ≤ #(Sp e) then 2 * d e * ∑ i ∈ Sp e, min 1 (ψ i) else 0

/-- The hypotheses on the gates of a slice: gates on at least two groups obey Eq. (137), and all other
gates are product unitaries. -/
structure SliceGates (a₀ c₀ : G) (Sp : ι → Finset G) (d : ι → ℝ) (γ : ι → GOp R) (e : ι) : Prop where
  ends : ¬ (a₀ ∈ Sp e ∧ c₀ ∈ Sp e)
  nonneg : 0 ≤ d e
  big : 2 ≤ #(Sp e) → IsGate a₀ c₀ (Sp e) (d e) (γ e)
  small : ¬ 2 ≤ #(Sp e) → ∃ U : ∀ g, Matrix (R g) (R g) ℂ,
    (∀ g, U g ∈ unitary (Matrix (R g) (R g) ℂ)) ∧ γ e = tens U

theorem Dom.mono {𝒱 : Set (GOp R × GOp R)} {X : GOp R} {N N' : ℝ} (h : Dom a₀ c₀ 𝒱 X N) (hN : N ≤ N') :
    Dom a₀ c₀ 𝒱 X N' := ⟨h.1.trans hN, fun p hp => (h.2 p hp).trans hN⟩

include hac in
/-- One slice of gates, processed from the last gate to the first one. -/
theorem slice_step {ψ : G → ℝ} (hψ : ∀ i, 0 ≤ ψ i) (l : List ι) :
    ∀ {𝒱 : Set (GOp R × GOp R)} {w : G → ℝ}, (∀ e ∈ l, SliceGates a₀ c₀ Sp d γ e) →
      Suffixes a₀ c₀ 𝒱 w → (∀ i, i ≠ c₀ → w i + (l.map (increment a₀ c₀ Sp d ψ i)).sum ≤ ψ i) →
      ∃ (𝒱' : Set (GOp R × GOp R)) (w' : G → ℝ), Suffixes a₀ c₀ 𝒱' w' ∧
        (∀ i, i ≠ c₀ → w' i ≤ w i + (l.map (increment a₀ c₀ Sp d ψ i)).sum) ∧
        ∀ X N, Dom a₀ c₀ 𝒱' X N →
          Dom a₀ c₀ 𝒱 ((l.map γ).prod * X) (Real.exp (l.map (gateCost a₀ Sp d ψ)).sum * N) := by
  have hhat : ∀ l, 0 ≤ hat c₀ ψ l := fun l => by
    unfold hat; split_ifs; exacts [zero_le_one, hψ l]
  have hinc : ∀ i e, 0 ≤ d e → 0 ≤ increment a₀ c₀ Sp d ψ i e := fun i e hd => by
    unfold increment; split_ifs
    · exact mul_nonneg (by positivity) (sum_nonneg fun l _ => hhat l)
    · exact le_rfl
  induction l with
  | nil =>
    intro 𝒱 w _ h _
    exact ⟨𝒱, w, h, fun i _ => by simp, fun X N hX => by simpa using hX⟩
  | cons e l ih =>
    intro 𝒱 w hg h hw
    have he := hg e List.mem_cons_self
    have hl : ∀ e ∈ l, SliceGates a₀ c₀ Sp d γ e := fun f hf => hg f (List.mem_cons_of_mem _ hf)
    have hsum : ∀ i, 0 ≤ (l.map (increment a₀ c₀ Sp d ψ i)).sum := fun i =>
      List.sum_nonneg (by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact hinc i f (hl f hf).nonneg)
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hw ⊢
    by_cases h2 : 2 ≤ #(Sp e)
    · by_cases ha : a₀ ∈ Sp e
      · -- a gate that meets `A` is moved to the left
        have hc : c₀ ∉ Sp e := fun hc => he.ends ⟨ha, hc⟩
        have e0 : ∀ i, increment a₀ c₀ Sp d ψ i e = 0 := fun i => if_neg fun h => h.2.1 ha
        simp only [e0, zero_add] at hw ⊢
        obtain ⟨𝒱', w', h3, h4, h5⟩ := ih hl h hw
        refine ⟨𝒱', w', h3, h4, fun X N hX => ?_⟩
        have h6 := (h.cap hac).dom_gate_of_left hac hc he.nonneg (he.big h2) (h5 X N hX)
        rw [Matrix.mul_assoc]
        refine h6.mono ?_
        rw [Real.exp_add, mul_assoc (Real.exp _) (Real.exp _) N]
        refine mul_le_mul_of_nonneg_right ?_ (h5 X N hX).1
        rw [gateCost, if_pos ⟨ha, h2⟩, add_comm]
        refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_)
          (mul_nonneg zero_le_two he.nonneg)) 1) (Real.add_one_le_exp _)
        have hic : i ≠ c₀ := fun h' => hc (h' ▸ hi)
        exact min_le_min_left 1 (by have := hw i hic; have := hsum i; linarith)
      · -- a gate on `BC` extends the suffix
        have h3 := h.extend hac ha he.nonneg
        have hhw : ∑ l ∈ Sp e, hat c₀ w l ≤ ∑ l ∈ Sp e, hat c₀ ψ l := sum_le_sum fun i _ => by
          unfold hat
          split_ifs with hi
          · exact le_rfl
          · have h1 := hw i hi
            have h2 := hsum i
            have h3 := hinc i e he.nonneg
            linarith
        have h4 : ∀ i, (w i + if i ∈ Sp e then (2 * d e + d e ^ 2) * ∑ l ∈ Sp e, hat c₀ w l else 0) ≤
            w i + increment a₀ c₀ Sp d ψ i e := fun i => by
          have hd := he.nonneg
          unfold increment
          by_cases hi : i ∈ Sp e
          · rw [if_pos hi, if_pos ⟨hi, ha, h2⟩]
            exact add_le_add_right (mul_le_mul_of_nonneg_left hhw (by positivity)) _
          · rw [if_neg hi, if_neg fun h => hi h.1]
        obtain ⟨𝒱', w', h5, h6, h7⟩ := ih hl h3 fun i hi => by
          have := h4 i; have := hw i hi; linarith
        refine ⟨𝒱', w', h5, fun i hi => (h6 i hi).trans (by have := h4 i; linarith), fun X N hX => ?_⟩
        have h8 := (h7 X N hX).gate (he.big h2)
        rw [Matrix.mul_assoc, gateCost, if_neg fun h => ha h.1, zero_add]
        exact h8
    · -- single-group gates cost nothing
      obtain ⟨U, hU, hγ⟩ := he.small h2
      have e0 : ∀ i, increment a₀ c₀ Sp d ψ i e = 0 := fun i => if_neg fun h => h2 h.2.2
      simp only [e0, zero_add] at hw ⊢
      obtain ⟨𝒱', w', h3, h4, h5⟩ := ih hl h hw
      refine ⟨𝒱', w', h3, h4, fun X N hX => ?_⟩
      rw [hγ, Matrix.mul_assoc, gateCost, if_neg fun h => h2 h.2, zero_add]
      exact h.dom_tens hac (h5 X N hX) hU

include hac in
/-- All slices. The weights after `m` slices are at most `φ m`. -/
theorem gnu_pow_le {φ : ℕ → G → ℝ} (l : List ι) (hg : ∀ e ∈ l, SliceGates a₀ c₀ Sp d γ e) (n : ℕ)
    (hφ0 : ∀ m i, 0 ≤ φ m i) (hφ : ∀ m, m < n → ∀ i, i ≠ c₀ →
      φ m i + (l.map (increment a₀ c₀ Sp d (φ (m + 1)) i)).sum ≤ φ (m + 1) i)
    {K : ℝ} (hK : ∀ m, m < n → (l.map (gateCost a₀ Sp d (φ (m + 1)))).sum ≤ K) :
    gnu a₀ c₀ ((l.map γ).prod ^ n) ≤ Real.exp (n * K) := by
  have key : ∀ m, m ≤ n → ∃ (𝒱 : Set (GOp R × GOp R)) (w : G → ℝ), Suffixes a₀ c₀ 𝒱 w ∧
      (∀ i, i ≠ c₀ → w i ≤ φ m i) ∧ ∀ X N, Dom a₀ c₀ 𝒱 X N →
        Dom a₀ c₀ {((1 : GOp R), (1 : GOp R))} ((l.map γ).prod ^ m * X) (Real.exp (m * K) * N) := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨_, _, suffixes_empty hac, fun i _ => hφ0 0 i, fun X N hX => by simpa using hX⟩
    | succ m ih =>
      intro hm
      obtain ⟨𝒱, w, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨𝒱', w', h4, h5, h6⟩ := slice_step hac (hφ0 (m + 1)) l hg h1 fun i hi =>
        (add_le_add_left (h2 i hi) _).trans (hφ m (by omega) i hi)
      refine ⟨𝒱', w', h4, fun i hi => (h5 i hi).trans
        ((add_le_add_left (h2 i hi) _).trans (hφ m (by omega) i hi)), fun X N hX => ?_⟩
      have h7 := h3 _ _ (h6 X N hX)
      rw [pow_succ, Matrix.mul_assoc]
      refine h7.mono ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hX.1
      push_cast
      linarith [hK m (by omega)]
  obtain ⟨𝒱, w, h1, -, h3⟩ := key n le_rfl
  have h4 : Dom a₀ c₀ 𝒱 (1 : GOp R) 1 := ⟨zero_le_one, fun p hp => by
    rw [Matrix.mul_one]
    exact gnu_right_le_one (h1.right p hp) (PressureIntegral.norm_unitary_le (h1.unit p hp))⟩
  simpa using (h3 _ _ h4).2 _ rfl

end Slice

/-! ### The transport estimate -/

section Transport
variable {ι : Type*} {E : Finset ι} {k : ι → GOp R} {Sp : ι → Finset G} {p : ι → ℝ} {κ : ℕ} {b : ℝ}

/-- The hypotheses of Lemma 8 for `K = ∑ e ∈ E, k e`, when `A` is the group `a₀` and `C` is the group
`c₀`. Terms on a single group are arbitrary. -/
structure Terms (a₀ c₀ : G) (E : Finset ι) (k : ι → GOp R) (Sp : ι → Finset G) (p : ι → ℝ) (κ : ℕ)
    (b : ℝ) : Prop where
  herm : ∀ e ∈ E, (k e).IsHermitian
  supp : ∀ e ∈ E, LocalOn (Sp e) (k e)
  ends : ∀ e ∈ E, ¬ (a₀ ∈ Sp e ∧ c₀ ∈ Sp e)
  card : ∀ e ∈ E, 2 ≤ #(Sp e) → #(Sp e) ≤ κ
  cost : ∀ e ∈ E, 2 ≤ #(Sp e) → piNorm (k e) ≤ p e
  incident : ∀ g, g ≠ a₀ → g ≠ c₀ → ∑ e ∈ E with g ∈ Sp e ∧ 2 ≤ #(Sp e), p e ≤ b

/-- A supersolution of the linear system (145), up to the factor `e^{λv} - 1`: it is one on `C`, zero on
`A`, and it changes by a factor of at most `θ` on every term that avoids `A`. -/
structure Profile (a₀ c₀ : G) (E : Finset ι) (Sp : ι → Finset G) (θ : ℝ) (ω : G → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ω i
  left : ω a₀ = 0
  right : ω c₀ = 1
  step : ∀ e ∈ E, a₀ ∉ Sp e → 2 ≤ #(Sp e) → ∀ i ∈ Sp e, ∀ l ∈ Sp e, ω l ≤ θ * ω i

/-- The cost of a term, and zero for terms on a single group. -/
def bigCost (Sp : ι → Finset G) (p : ι → ℝ) (e : ι) : ℝ := if 2 ≤ #(Sp e) then p e else 0

theorem Terms.bigCost_nonneg (h : Terms a₀ c₀ E k Sp p κ b) {e : ι} (he : e ∈ E) : 0 ≤ bigCost Sp p e := by
  unfold bigCost
  split_ifs with h2
  exacts [(piNorm_nonneg _).trans (h.cost e he h2), le_rfl]

theorem sum_exp_sub_one_le {J : Type*} (s : Finset J) {f : J → ℝ} (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∑ j ∈ s, (Real.exp (f j) - 1) ≤ Real.exp (∑ j ∈ s, f j) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Real.exp_add]
    have h1 := ih fun j hj => hf j (mem_insert_of_mem hj)
    have h2 := Real.one_le_exp (hf a (mem_insert_self a s))
    have h3 := Real.one_le_exp (sum_nonneg fun j hj => hf j (mem_insert_of_mem hj))
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]

/-- One slice of duration `s` raises the weights `(e^{λv} - 1) ω` to at most `(e^{λ(v+s)} - 1) ω`. -/
theorem supersolution (h : Terms a₀ c₀ E k Sp p κ b) {θ Λ : ℝ} {ω : G → ℝ}
    (hω : Profile a₀ c₀ E Sp θ ω) (hθ : 0 ≤ θ) {s v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hΛ : 0 ≤ Λ)
    (hstep : κ * θ * (Real.exp (2 * s * b) - 1) ≤ 1 - Real.exp (-(Λ * s))) {i : G} (hi : i ≠ c₀) :
    (Real.exp (Λ * v) - 1) * ω i +
      (E.toList.map (increment a₀ c₀ Sp (fun e => Real.exp (s * bigCost Sp p e) - 1)
        (fun i => (Real.exp (Λ * (v + s)) - 1) * ω i) i)).sum ≤ (Real.exp (Λ * (v + s)) - 1) * ω i := by
  rw [sum_map_toList]
  by_cases hia : i = a₀
  · -- the weight on `A` stays zero
    have e0 : ∀ e ∈ E, increment a₀ c₀ Sp (fun e => Real.exp (s * bigCost Sp p e) - 1)
        (fun i => (Real.exp (Λ * (v + s)) - 1) * ω i) i e = 0 := fun e _ =>
      if_neg fun h' => h'.2.1 (hia ▸ h'.1)
    rw [sum_eq_zero e0, hia, hω.left]; simp
  set T := Real.exp (Λ * (v + s)) with hT
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  have hhat : ∀ l, hat c₀ (fun i => (T - 1) * ω i) l ≤ T * ω l := fun l => by
    unfold hat
    split_ifs with hl
    · rw [hl, hω.right]; linarith
    · nlinarith [hω.nonneg l]
  have h1 : ∀ e ∈ E, increment a₀ c₀ Sp (fun e => Real.exp (s * bigCost Sp p e) - 1)
      (fun i => (T - 1) * ω i) i e ≤
      if i ∈ Sp e ∧ 2 ≤ #(Sp e) then (Real.exp (2 * s * p e) - 1) * (κ * (T * (θ * ω i))) else 0 := by
    intro e he
    unfold increment
    by_cases h2 : i ∈ Sp e ∧ a₀ ∉ Sp e ∧ 2 ≤ #(Sp e)
    · obtain ⟨hiS, haS, hcard⟩ := h2
      rw [if_pos ⟨hiS, haS, hcard⟩, if_pos ⟨hiS, hcard⟩]
      have hp : bigCost Sp p e = p e := if_pos hcard
      have hp0 : 0 ≤ p e := hp ▸ h.bigCost_nonneg he
      have e1 : 2 * (Real.exp (s * bigCost Sp p e) - 1) + (Real.exp (s * bigCost Sp p e) - 1) ^ 2 =
          Real.exp (2 * s * p e) - 1 := by
        rw [hp, show 2 * s * p e = s * p e + s * p e by ring, Real.exp_add]; ring
      have h3 : 0 ≤ Real.exp (2 * s * p e) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ h3
      calc ∑ l ∈ Sp e, hat c₀ (fun i => (T - 1) * ω i) l ≤ ∑ l ∈ Sp e, T * (θ * ω i) :=
            sum_le_sum fun l hl => (hhat l).trans
              (mul_le_mul_of_nonneg_left (hω.step e he haS hcard i hiS l hl) (by linarith))
        _ = #(Sp e) * (T * (θ * ω i)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ κ * (T * (θ * ω i)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast h.card e he hcard) ?_
            exact mul_nonneg (by linarith) (mul_nonneg hθ (hω.nonneg i))
    · rw [if_neg h2]
      split_ifs with h3
      · have hp0 : 0 ≤ p e := (piNorm_nonneg _).trans (h.cost e he h3.2)
        refine mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) ?_
        exact mul_nonneg (Nat.cast_nonneg κ) (mul_nonneg (by linarith) (mul_nonneg hθ (hω.nonneg i)))
      · exact le_rfl
  have h2 : ∑ e ∈ E with i ∈ Sp e ∧ 2 ≤ #(Sp e), (Real.exp (2 * s * p e) - 1) ≤
      Real.exp (2 * s * b) - 1 := by
    refine (sum_exp_sub_one_le _ fun e he => ?_).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    · have he' := mem_filter.mp he
      have hp0 : 0 ≤ p e := (piNorm_nonneg _).trans (h.cost e he'.1 he'.2.2)
      positivity
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.incident i hia hi) (by positivity)
  have hC : 0 ≤ κ * (T * (θ * ω i)) :=
    mul_nonneg (Nat.cast_nonneg κ) (mul_nonneg (by linarith) (mul_nonneg hθ (hω.nonneg i)))
  have h3 : ∑ e ∈ E, increment a₀ c₀ Sp (fun e => Real.exp (s * bigCost Sp p e) - 1)
      (fun i => (T - 1) * ω i) i e ≤ (1 - Real.exp (-(Λ * s))) * (T * ω i) := by
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, ← sum_mul]
    calc _ ≤ (Real.exp (2 * s * b) - 1) * (κ * (T * (θ * ω i))) := mul_le_mul_of_nonneg_right h2 hC
      _ = κ * θ * (Real.exp (2 * s * b) - 1) * (T * ω i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep (mul_nonneg (by linarith) (hω.nonneg i))
  have h4 : Real.exp (-(Λ * s)) * T = Real.exp (Λ * v) := by
    rw [hT, ← Real.exp_add]; congr 1; ring
  calc _ ≤ (Real.exp (Λ * v) - 1) * ω i + (1 - Real.exp (-(Λ * s))) * (T * ω i) := by linarith
    _ = (Real.exp (Λ * v) - 1) * ω i + (T - Real.exp (-(Λ * s)) * T) * ω i := by ring
    _ = _ := by rw [h4]; ring

theorem conjTranspose_exp_neg_I {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (-(Complex.I * t) • H))ᴴ = NormedSpace.exp ((Complex.I * t) • H) := by
  rw [← EvoAux.conjTranspose_exp_I hH, conjTranspose_conjTranspose]

/-- **Eq. (137)** for one gate `e^{-isk}` of the product formula. -/
theorem Terms.sliceGates [∀ g, Nonempty (R g)] (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b) (s : ℝ)
    {e : ι} (he : e ∈ E) :
    SliceGates a₀ c₀ Sp (fun e => Real.exp (|s| * bigCost Sp p e) - 1)
      (fun e => NormedSpace.exp (-(Complex.I * s) • k e)) e where
  ends := h.ends e he
  nonneg := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (abs_nonneg s) (h.bigCost_nonneg he)))
  big hcard := by
    have hp : bigCost Sp p e = p e := if_pos hcard
    have hπ := PiLe.of_piNorm hac (h.supp e he) (h.cost e he hcard)
    have hp0 : 0 ≤ |s| * bigCost Sp p e := mul_nonneg (abs_nonneg s) (h.bigCost_nonneg he)
    have hn : ‖(Complex.I * s : ℂ)‖ = |s| := by simp
    refine ⟨exp_neg_I_smul_mem_unitary (h.herm e he) s, ((h.supp e he).smul _).exp, ?_, ?_⟩
    · refine PiLe.exp_sub_one hac ?_ hp0
      have := hπ.smul hac (-(Complex.I * s))
      rwa [norm_neg, hn, ← hp] at this
    · rw [conjTranspose_exp_neg_I (h.herm e he)]
      refine PiLe.exp_sub_one hac ?_ hp0
      have := hπ.smul hac (Complex.I * s)
      rwa [hn, ← hp] at this
  small hcard := by
    -- the support is contained in one group
    have h1 : #(Sp e) ≤ 1 := by omega
    obtain ⟨g, hg⟩ : ∃ g, Sp e ⊆ {g} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
      · exact ⟨a₀, by rw [card_eq_zero.mp h0]; exact empty_subset _⟩
      · obtain ⟨g, hg⟩ := card_eq_one.mp h0
        exact ⟨g, hg.subset⟩
    exact exists_isProd_of_unitary (((h.supp e he).mono hg).smul _).exp
      (exp_neg_I_smul_mem_unitary (h.herm e he) s)

/-- The derivative at zero of a product of factors that start at the identity. -/
theorem hasDerivAt_list_prod {n : Type*} [Fintype n] [DecidableEq n] {f : ι → ℝ → Matrix n n ℂ}
    {f' : ι → Matrix n n ℂ} (hf0 : ∀ e, f e 0 = 1) (hf : ∀ e, HasDerivAt (f e) (f' e) 0) (l : List ι) :
    HasDerivAt (fun s => (l.map fun e => f e s).prod) (l.map f').sum 0 := by
  induction l with
  | nil => simpa using hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)
  | cons e l ih =>
    have h1 := (hf e).mul ih
    have h2 : (l.map fun e => f e 0).prod = 1 := by simp [hf0]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine h1.congr_deriv ?_
    rw [h2, hf0, Matrix.mul_one, Matrix.one_mul]

theorem tendsto_mul_exp_sub_one (x : ℝ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (Real.exp (x / n) - 1)) Filter.atTop (nhds x) := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (x * s)) x 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul x).exp
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h1 := h.tendsto_slope_zero_right.comp ht
  refine h1.congr fun n => ?_
  simp [div_eq_mul_inv]

/-- **Eq. (144)**, in integrated form and with the explicit supersolution `(e^{λv} - 1) ω` of (145): only the
terms that meet both `A` and `B` contribute. -/
theorem gnu_exp_le [∀ g, Nonempty (R g)] (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b) {θ Λ : ℝ}
    {ω : G → ℝ} (hω : Profile a₀ c₀ E Sp θ ω) (hθ : 0 ≤ θ) (hΛ : 0 < Λ) (hb : 2 * (κ * θ * b) < Λ)
    (t : ℝ) :
    gnu a₀ c₀ (NormedSpace.exp (-(Complex.I * t) • ∑ e ∈ E, k e)) ≤
      Real.exp (∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e),
        2 * (|t| * p e) * ∑ i ∈ Sp e, min 1 ((Real.exp (Λ * |t|) - 1) * ω i)) := by
  -- the product formula
  let F : ℝ → GOp R := fun s =>
    (E.toList.map fun e => NormedSpace.exp (-(Complex.I * ((t * s : ℝ) : ℂ)) • k e)).prod
  have hF0 : F 0 = 1 := by simp [F]
  have hF : HasDerivAt F (-(Complex.I * t) • ∑ e ∈ E, k e) 0 := by
    have h1 := hasDerivAt_list_prod (ι := ι)
      (f := fun e s => NormedSpace.exp (-(Complex.I * ((t * s : ℝ) : ℂ)) • k e))
      (f' := fun e => -(Complex.I * t) • k e) (fun e => by simp) (fun e => by
        have h2 := EvoAux.hasDerivAt_exp_comp (k e) (-Complex.I) ((hasDerivAt_id' (0 : ℝ)).const_mul t)
        simpa [neg_mul] using h2) E.toList
    rw [sum_map_toList, ← smul_sum] at h1
    exact h1
  haveI : Nonempty (∀ g, R g) := ⟨fun g => Classical.arbitrary (R g)⟩
  have hlim := JointAreaLaws.product_formula hF0 hF
  have hlim' := ((continuous_gnu hac).tendsto _).comp hlim
  -- the costs converge
  let c : ι → ℝ := fun e => ∑ i ∈ Sp e, min 1 ((Real.exp (Λ * |t|) - 1) * ω i)
  have hcost : Filter.Tendsto (fun n : ℕ => Real.exp (∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e),
      2 * ((n : ℝ) * (Real.exp (|t| * p e / n) - 1)) * c e)) Filter.atTop
      (nhds (Real.exp (∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e), 2 * (|t| * p e) * c e))) := by
    refine (Real.continuous_exp.tendsto _).comp (tendsto_finset_sum _ fun e _ => ?_)
    exact ((tendsto_mul_exp_sub_one (|t| * p e)).const_mul 2).mul_const _
  -- for small slices the weights obey the supersolution inequality
  have hev : ∀ᶠ n : ℕ in Filter.atTop, κ * θ * (Real.exp (2 * (|t| / n) * b) - 1) ≤
      1 - Real.exp (-(Λ * (|t| / n))) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * (κ * θ * b) * Real.exp ((2 * |b| + Λ) * (|t| / n)))
        Filter.atTop (nhds (2 * (κ * θ * b) * Real.exp ((2 * |b| + Λ) * 0))) :=
      ((Real.continuous_exp.tendsto _).comp
        ((tendsto_const_div_atTop_nhds_zero_nat |t|).const_mul _)).const_mul _
    rw [mul_zero, Real.exp_zero, mul_one] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hb)] with n hn
    set s := |t| / n with hs
    have hs0 : 0 ≤ s := by positivity
    have h2 : Real.exp (2 * s * b) - 1 ≤ 2 * s * b * Real.exp (2 * s * b) := by
      have := Real.add_one_le_exp (-(2 * s * b))
      have h3 := mul_le_mul_of_nonneg_right this (Real.exp_pos (2 * s * b)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      linarith
    have h4 : Λ * s * Real.exp (-(Λ * s)) ≤ 1 - Real.exp (-(Λ * s)) := by
      have := Real.add_one_le_exp (Λ * s)
      have h5 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(Λ * s))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
      linarith
    refine le_trans ?_ h4
    have hκθ : 0 ≤ κ * θ := by positivity
    have h6 : Real.exp (2 * s * b) ≤ Real.exp ((2 * |b| + Λ) * s) * Real.exp (-(Λ * s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (le_abs_self b) hs0
      linarith
    rcases le_total 0 b with hb0 | hb0
    · calc κ * θ * (Real.exp (2 * s * b) - 1) ≤ κ * θ * (2 * s * b * Real.exp (2 * s * b)) :=
            mul_le_mul_of_nonneg_left h2 hκθ
        _ ≤ κ * θ * (2 * s * b * (Real.exp ((2 * |b| + Λ) * s) * Real.exp (-(Λ * s)))) := by gcongr
        _ = 2 * (κ * θ * b) * Real.exp ((2 * |b| + Λ) * s) * (s * Real.exp (-(Λ * s))) := by ring
        _ ≤ Λ * (s * Real.exp (-(Λ * s))) := by gcongr
        _ = _ := by ring
    · have h7 : Real.exp (2 * s * b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb0)
      calc κ * θ * (Real.exp (2 * s * b) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hκθ (by linarith)
        _ ≤ _ := by positivity
  refine le_of_tendsto_of_tendsto hlim' hcost ?_
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with n hn hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  -- apply the discrete estimate
  have hs : |t * (n : ℝ)⁻¹| = |t| / n := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn1), div_eq_mul_inv]
  have hg : ∀ e ∈ E.toList, SliceGates a₀ c₀ Sp (fun e => Real.exp (|t| / n * bigCost Sp p e) - 1)
      (fun e => NormedSpace.exp (-(Complex.I * ((t * (n : ℝ)⁻¹ : ℝ) : ℂ)) • k e)) e := fun e he => by
    have := h.sliceGates hac (t * (n : ℝ)⁻¹) (mem_toList.mp he)
    rwa [hs] at this
  have hexp : ∀ m : ℕ, 1 ≤ Real.exp (Λ * (m * (|t| / n))) := fun m => Real.one_le_exp (by positivity)
  have hmain := gnu_pow_le hac (φ := fun m i => (Real.exp (Λ * (m * (|t| / n))) - 1) * ω i) E.toList hg n
    (fun m i => mul_nonneg (sub_nonneg.mpr (hexp m)) (hω.nonneg i)) (fun m _ i hi => by
      have := supersolution h hω hθ (s := |t| / n) (v := m * (|t| / n)) (by positivity) (by positivity)
        hΛ.le hn hi
      rw [show (m : ℝ) * (|t| / n) + |t| / n = ((m + 1 : ℕ) : ℝ) * (|t| / n) by push_cast; ring] at this
      exact this)
    (K := ∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e), 2 * (Real.exp (|t| * p e / n) - 1) * c e)
    (fun m hm => by
      rw [sum_map_toList, sum_filter]
      refine sum_le_sum fun e he => ?_
      unfold gateCost
      split_ifs with h2
      · have hp : bigCost Sp p e = p e := if_pos h2.2
        have hp0 : 0 ≤ p e := hp ▸ h.bigCost_nonneg he
        beta_reduce
        rw [hp, show |t| / n * p e = |t| * p e / n by ring]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mul_nonneg zero_le_two
          (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
        refine min_le_min_left 1 (mul_le_mul_of_nonneg_right (sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hΛ.le)) 1) (hω.nonneg i))
        have h3 : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
        calc ((m + 1 : ℕ) : ℝ) * (|t| / n) ≤ n * (|t| / n) := by gcongr
          _ = |t| := by field_simp
      · exact le_rfl)
  refine hmain.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

end Transport

/-! ### Distances in interaction steps -/

section Chains
variable {ι : Type*} {E : Finset ι} {k : ι → GOp R} {Sp : ι → Finset G} {p : ι → ℝ} {κ : ℕ} {b : ℝ}

/-- The terms in the list, all of which avoid `a₀`, lead from the set `T` of groups to `c₀`: consecutive
supports intersect, starting with `T`, and the last one contains `c₀`. -/
def Connects (Sp : ι → Finset G) (a₀ c₀ : G) : Finset G → List ι → Prop
  | T, [] => c₀ ∈ T
  | T, e :: l => a₀ ∉ Sp e ∧ ¬ Disjoint T (Sp e) ∧ Connects Sp a₀ c₀ (Sp e) l

omit [Fintype G] [DecidableEq G] in
theorem Connects.mono {T T' : Finset G} (hT : T ⊆ T') {l : List ι} (h : Connects Sp a₀ c₀ T l) :
    Connects Sp a₀ c₀ T' l := by
  cases l with
  | nil => exact hT h
  | cons e l => exact ⟨h.1, fun h' => h.2.1 (h'.mono_left hT), h.2.2⟩

/-- `C` can be reached from the group `g` in `n` steps. -/
def Reach (E : Finset ι) (Sp : ι → Finset G) (a₀ c₀ : G) (n : ℕ) (g : G) : Prop :=
  ∃ l : List ι, (∀ e ∈ l, e ∈ E) ∧ l.length = n ∧ Connects Sp a₀ c₀ {g} l

open Classical in
/-- The profile `e^{-n}`, where `n` is the distance to `C` in interaction steps. -/
def distProfile (E : Finset ι) (Sp : ι → Finset G) (a₀ c₀ : G) (g : G) : ℝ :=
  if g = a₀ then 0 else
    if h : ∃ n, Reach E Sp a₀ c₀ n g then Real.exp (-(Nat.find h : ℝ)) else 0

omit [Fintype G] in
theorem distProfile_le (g : G) {r : ℕ} (h : ∀ n, Reach E Sp a₀ c₀ n g → r ≤ n) :
    distProfile E Sp a₀ c₀ g ≤ Real.exp (-(r : ℝ)) := by
  classical
  unfold distProfile
  split_ifs with h1 h2
  · exact (Real.exp_pos _).le
  · have h3 := h _ (Nat.find_spec h2)
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h3))
  · exact (Real.exp_pos _).le

omit [Fintype G] in
theorem profile_distProfile (hac : a₀ ≠ c₀) :
    Profile a₀ c₀ E Sp (Real.exp 1) (distProfile E Sp a₀ c₀) := by
  classical
  refine ⟨fun i => ?_, if_pos rfl, ?_, fun e he ha _ i hi l hl => ?_⟩
  · unfold distProfile
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le, le_rfl]
  · have h : ∃ n, Reach E Sp a₀ c₀ n c₀ := ⟨0, [], by simp, rfl, mem_singleton_self c₀⟩
    have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).mpr ⟨[], by simp, rfl, mem_singleton_self c₀⟩
    rw [distProfile, if_neg hac.symm, dif_pos h, h0]; simp
  · have hia : i ≠ a₀ := fun h => ha (h ▸ hi)
    have hla : l ≠ a₀ := fun h => ha (h ▸ hl)
    by_cases h : ∃ n, Reach E Sp a₀ c₀ n l
    · -- one more step leads from `i` to the chain of `l`
      obtain ⟨L, h1, h2, h3⟩ := Nat.find_spec h
      have h4 : Reach E Sp a₀ c₀ (Nat.find h + 1) i := by
        refine ⟨e :: L, fun f hf => ?_, by simp [h2], ha, ?_, h3.mono (singleton_subset_iff.mpr hl)⟩
        · rcases List.mem_cons.mp hf with rfl | hf
          exacts [he, h1 f hf]
        · rw [disjoint_singleton_left]; exact fun h => h hi
      have h5 : ∃ n, Reach E Sp a₀ c₀ n i := ⟨_, h4⟩
      have h6 : Nat.find h5 ≤ Nat.find h + 1 := Nat.find_min' h5 h4
      rw [distProfile, distProfile, if_neg hla, if_neg hia, dif_pos h, dif_pos h5, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (Nat.find h5 : ℝ) ≤ Nat.find h + 1 := by exact_mod_cast h6
      linarith
    · rw [distProfile, if_neg hla, dif_neg h]
      refine mul_nonneg (Real.exp_pos _).le ?_
      unfold distProfile
      split_ifs
      exacts [le_rfl, (Real.exp_pos _).le, le_rfl]

/-- The bound on one crossing term, with the cap at one for large times. -/
theorem abs_mul_min_le {Λ t : ℝ} {r : ℕ} (hr : 1 ≤ r) (hΛ : 1 ≤ Λ) :
    |t| * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r : ℝ))) ≤
      2 * Λ * Real.exp (-(Real.pi / 8 * (r / Λ))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have ht0 := abs_nonneg t
  set T := (r : ℝ) / (2 * Λ) with hT
  have hT0 : 0 < T := by positivity
  have hE : Real.exp (-(Real.pi / 4 * T)) = Real.exp (-(Real.pi / 8 * (r / Λ))) := by
    congr 1; rw [hT]; field_simp; ring
  rcases le_or_gt |t| T with h | h
  · -- small times
    have h1 : Real.exp (Λ * |t|) - 1 ≤ Λ * |t| * Real.exp (Λ * |t|) := by
      have := Real.add_one_le_exp (-(Λ * |t|))
      have h3 := mul_le_mul_of_nonneg_right this (Real.exp_pos (Λ * |t|)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      linarith
    have h2 : Λ * |t| ≤ r / 2 := by
      calc Λ * |t| ≤ Λ * T := by gcongr
        _ = r / 2 := by rw [hT]; field_simp
    have h3 : Real.pi / 8 * (r / Λ) ≤ r / 2 := by
      calc Real.pi / 8 * (r / Λ) ≤ 4 / 8 * (r / 1) := by gcongr
        _ = r / 2 := by ring
    have h4 : Real.exp (Λ * |t|) * Real.exp (-(r : ℝ)) ≤ Real.exp (-(Real.pi / 8 * (r / Λ))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc |t| * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r : ℝ)))
        ≤ |t| * ((Λ * |t| * Real.exp (Λ * |t|)) * Real.exp (-(r : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) ht0
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Λ * t ^ 2 * (Real.exp (Λ * |t|) * Real.exp (-(r : ℝ))) := by rw [← sq_abs t]; ring
      _ ≤ Λ * t ^ 2 * Real.exp (-(Real.pi / 8 * (r / Λ))) := by gcongr
      _ = Λ * Real.exp (-(Real.pi / 8 * (r / Λ))) * t ^ 2 * 1 := by ring
      _ ≤ 2 * Λ * Real.exp (-(Real.pi / 8 * (r / Λ))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
          gcongr
          · linarith
          · exact Real.one_le_exp (by positivity)
  · -- large times
    have h1 := PressureIntegral.abs_le_of_lt hT0 h
    rw [hE] at h1
    calc |t| * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r : ℝ))) ≤ |t| * 1 := by
          gcongr; exact min_le_left _ _
      _ = |t| := mul_one _
      _ ≤ t ^ 2 / T * Real.exp (-(Real.pi / 8 * (r / Λ))) * Real.exp (Real.pi / 4 * |t|) := h1
      _ = 2 * Λ / r * Real.exp (-(Real.pi / 8 * (r / Λ))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
          rw [hT]; field_simp
      _ ≤ 2 * Λ / 1 * Real.exp (-(Real.pi / 8 * (r / Λ))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
          gcongr
      _ = _ := by rw [div_one]

/-- The transport estimate with the distances `r e` of the crossing terms, as a quadratic bound with an
exponential factor. This is the form needed for the pressure integral. -/
theorem gnu_exp_le_dist [∀ g, Nonempty (R g)] (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b)
    (hb0 : 0 ≤ b) {r : ι → ℕ} (hr1 : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → 1 ≤ r e)
    (hr : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      Connects Sp a₀ c₀ (Sp e \ {a₀}) l → r e ≤ l.length) (t : ℝ) :
    gnu a₀ c₀ (NormedSpace.exp (-(Complex.I * t) • ∑ e ∈ E, k e)) ≤
      Real.exp ((∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e), 24 * (κ * (κ + 1) * (1 + b)) * p e *
        Real.exp (-(r e / (16 * ((κ + 1) * (1 + b)))))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|)) := by
  set Λ : ℝ := 6 * ((κ + 1) * (1 + b)) with hΛ
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hΛ1 : 1 ≤ Λ := by nlinarith [mul_nonneg hκ hb0]
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hbΛ : 2 * (κ * Real.exp 1 * b) < Λ := by
    have h1 : κ * Real.exp 1 * b ≤ κ * 3 * b := by gcongr
    nlinarith [mul_nonneg hκ hb0]
  refine (gnu_exp_le hac h (profile_distProfile hac) (Real.exp_pos 1).le (by linarith) hbΛ t).trans
    (Real.exp_le_exp.mpr ?_)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun e he => ?_
  obtain ⟨heE, ha, hcard⟩ := mem_filter.mp he
  have hp0 : 0 ≤ p e := (piNorm_nonneg _).trans (h.cost e heE hcard)
  have h1 : ∀ i ∈ Sp e, min 1 ((Real.exp (Λ * |t|) - 1) * distProfile E Sp a₀ c₀ i) ≤
      min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r e : ℝ))) := fun i hi => by
    have h2 : 0 ≤ Real.exp (Λ * |t|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    refine min_le_min_left 1 (mul_le_mul_of_nonneg_left ?_ h2)
    by_cases hia : i = a₀
    · rw [hia, distProfile, if_pos rfl]; exact (Real.exp_pos _).le
    · refine distProfile_le i fun n hn => ?_
      obtain ⟨l, h3, rfl, h4⟩ := hn
      exact hr e heE ha hcard l h3 (h4.mono (by simp [hi, hia]))
  have h2 : ∑ i ∈ Sp e, min 1 ((Real.exp (Λ * |t|) - 1) * distProfile E Sp a₀ c₀ i) ≤
      κ * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r e : ℝ))) := by
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast h.card e heE hcard) (le_min zero_le_one ?_)
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (Real.exp_pos _).le
  have h3 := abs_mul_min_le (t := t) (hr1 e heE ha hcard) hΛ1
  have h4 : Real.exp (-(Real.pi / 8 * (r e / Λ))) ≤ Real.exp (-(r e / (16 * ((κ + 1) * (1 + b))))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hpos : 0 < (κ + 1 : ℝ) * (1 + b) := by positivity
    calc (r e : ℝ) / (16 * ((κ + 1) * (1 + b))) = 3 / 8 * (r e / Λ) := by
          rw [hΛ]; field_simp; ring
      _ ≤ Real.pi / 8 * (r e / Λ) := by
          gcongr; exact Real.pi_gt_three.le
  calc 2 * (|t| * p e) * ∑ i ∈ Sp e, min 1 ((Real.exp (Λ * |t|) - 1) * distProfile E Sp a₀ c₀ i)
      ≤ 2 * (|t| * p e) * (κ * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r e : ℝ)))) := by gcongr
    _ = 2 * κ * p e * (|t| * min 1 ((Real.exp (Λ * |t|) - 1) * Real.exp (-(r e : ℝ)))) := by ring
    _ ≤ 2 * κ * p e * (2 * Λ * Real.exp (-(Real.pi / 8 * (r e / Λ))) * t ^ 2 *
        Real.exp (Real.pi / 4 * |t|)) := by gcongr
    _ ≤ 2 * κ * p e * (2 * Λ * Real.exp (-(r e / (16 * ((κ + 1) * (1 + b))))) * t ^ 2 *
        Real.exp (Real.pi / 4 * |t|)) := by gcongr
    _ = _ := by rw [hΛ]; ring

end Chains

/-! ### The three systems `A`, `B`, `C` -/

/-- The groups in the buffer. -/
abbrev Mid (a₀ c₀ : G) := {g : G // g ≠ a₀ ∧ g ≠ c₀}

/-- The configurations of the buffer. -/
def MidConf (R : G → Type) (a₀ c₀ : G) : Type := ∀ g : Mid a₀ c₀, R g

instance (a₀ c₀ : G) : Fintype (MidConf R a₀ c₀) := inferInstanceAs (Fintype (∀ g : Mid a₀ c₀, R g))

instance (a₀ c₀ : G) : DecidableEq (MidConf R a₀ c₀) :=
  inferInstanceAs (DecidableEq (∀ g : Mid a₀ c₀, R g))

instance (a₀ c₀ : G) [∀ g, Nonempty (R g)] : Nonempty (MidConf R a₀ c₀) :=
  inferInstanceAs (Nonempty (∀ g : Mid a₀ c₀, R g))

/-- The tensor factors ordered as `A`, `B`, `C`, where `A` is the group `a₀`, `C` is the group `c₀` and
`B` consists of all other groups. -/
def tri (R : G → Type) {a₀ c₀ : G} (hac : a₀ ≠ c₀) :
    (R a₀ × MidConf R a₀ c₀) × R c₀ ≃ ∀ g, R g where
  toFun p g := if h : g = a₀ then h.symm ▸ p.1.1 else if h' : g = c₀ then h'.symm ▸ p.2 else
    p.1.2 ⟨g, h, h'⟩
  invFun x := ((x a₀, fun g => x g.1), x c₀)
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ (funext fun g => ?_)) ?_
    · simp
    · simp [g.2.1, g.2.2]
    · simp [hac.symm]
  right_inv x := by
    funext g
    by_cases h : g = a₀
    · subst h; simp
    · by_cases h' : g = c₀
      · subst h'; simp [h]
      · simp [h, h']

section Tri
variable (hac : a₀ ≠ c₀)

omit [Fintype G] [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tri_left (p : (R a₀ × MidConf R a₀ c₀) × R c₀) : tri R hac p a₀ = p.1.1 := by simp [tri]

omit [Fintype G] [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tri_right (p : (R a₀ × MidConf R a₀ c₀) × R c₀) : tri R hac p c₀ = p.2 := by
  simp [tri, hac.symm]

omit [Fintype G] [∀ g, Fintype (R g)] [∀ g, DecidableEq (R g)] in
theorem tri_mid (p : (R a₀ × MidConf R a₀ c₀) × R c₀) (g : Mid a₀ c₀) : tri R hac p g = p.1.2 g := by
  simp [tri, g.2.1, g.2.2]

open scoped Kronecker

omit [∀ g, Fintype (R g)] in
theorem site_apply (g : G) (u : Matrix (R g) (R g) ℂ) (x y : ∀ g, R g) :
    site g u x y = if ∀ h, h ≠ g → x h = y h then u (x g) (y g) else 0 := by
  rw [site_eq_tensAt, tensAt_apply, tens_update_apply]
  simp only [Pi.one_apply, one_apply, prod_ite_zero, prod_const_one, mem_erase, mem_univ, and_true]
  split_ifs <;> simp

omit [∀ g, Fintype (R g)] in
theorem site_right_submatrix (M : Matrix (R c₀) (R c₀) ℂ) :
    (site c₀ M).submatrix (tri R hac) (tri R hac) = (1 : Matrix (R a₀ × MidConf R a₀ c₀) _ ℂ) ⊗ₖ M := by
  ext ⟨⟨a, m⟩, c⟩ ⟨⟨a', m'⟩, c'⟩
  rw [submatrix_apply, site_apply, kroneckerMap_apply, tri_right, tri_right]
  have h : (∀ h, h ≠ c₀ → tri R hac ((a, m), c) h = tri R hac ((a', m'), c') h) ↔ (a, m) = (a', m') := by
    constructor
    · intro h
      refine Prod.ext ?_ (funext fun g => ?_)
      · simpa only [tri_left] using h a₀ hac
      · simpa only [tri_mid] using h g g.2.2
    · rintro h g hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      by_cases hga : g = a₀
      · subst hga; simp only [tri_left]
      · exact (tri_mid (R := R) hac ((a, m), c) ⟨g, hga, hg⟩).trans
          (tri_mid (R := R) hac ((a, m), c') ⟨g, hga, hg⟩).symm
  simp only [h, one_apply]
  split_ifs <;> simp

theorem site_left_submatrix (M : Matrix (R a₀) (R a₀) ℂ) :
    (site a₀ M).submatrix (tri R hac) (tri R hac) =
      onAB (R c₀) (M ⊗ₖ (1 : Matrix (MidConf R a₀ c₀) (MidConf R a₀ c₀) ℂ)) := by
  ext ⟨⟨a, m⟩, c⟩ ⟨⟨a', m'⟩, c'⟩
  rw [submatrix_apply, site_apply, onAB_apply, kroneckerMap_apply, tri_left, tri_left]
  have h : (∀ h, h ≠ a₀ → tri R hac ((a, m), c) h = tri R hac ((a', m'), c') h) ↔ c = c' ∧ m = m' := by
    constructor
    · intro h
      refine ⟨by simpa only [tri_right] using h c₀ hac.symm, funext fun g => ?_⟩
      simpa only [tri_mid] using h g g.2.1
    · rintro ⟨rfl, rfl⟩ g hg
      by_cases hgc : g = c₀
      · subst hgc; simp only [tri_right]
      · exact (tri_mid (R := R) hac ((a, m), c) ⟨g, hg, hgc⟩).trans
          (tri_mid (R := R) hac ((a', m), c) ⟨g, hg, hgc⟩).symm
  simp only [h, one_apply]
  by_cases h1 : c = c' <;> by_cases h2 : m = m' <;> simp [h1, h2]

/-- An operator that commutes with all operators on the second factor acts on the first factor. -/
theorem exists_eq_kronecker_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {W : Matrix (m × n) (m × n) ℂ} (h : ∀ M : Matrix n n ℂ, Commute W ((1 : Matrix m m ℂ) ⊗ₖ M)) :
    ∃ L : Matrix m m ℂ, W = L ⊗ₖ (1 : Matrix n n ℂ) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨c⟩⟩
  · exact ⟨0, by ext ⟨i, a⟩; exact hn.elim a⟩
  refine ⟨of fun i j => W (i, c) (j, c), ?_⟩
  have key : ∀ (i j : m) (a b a' b' : n), W (i, a) (j, a') * (if b' = b then 1 else 0) =
      (if a = a' then 1 else 0) * W (i, b') (j, b) := by
    intro i j a b a' b'
    have h1 := congrFun (congrFun (h (single a' b' 1)).eq (i, a)) (j, b)
    simp only [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, single_apply] at h1
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, sum_ite_eq,
      mem_univ, if_true] at h1
    rw [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    simpa [eq_comm] using h1
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [kroneckerMap_apply, of_apply, one_apply]
  have h1 := key i j a c b c
  rw [if_pos rfl, mul_one] at h1
  rw [h1, mul_comm]

/-- A local operator commutes with all product operators outside its support. -/
theorem LocalOn.commute_tens {Z : Finset G} {O : GOp R} (h : LocalOn Z O) (s : Finset G) :
    Disjoint s Z → ∀ U : ∀ g, Matrix (R g) (R g) ℂ, (∀ g ∉ s, U g = 1) →
      Commute O (BufferDecay.tens U) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ U hU
    rw [show U = 1 from funext fun g => hU g (notMem_empty g), tens_one]
    exact Commute.one_right O
  | insert g s hg ih =>
    intro hs U hU
    rw [disjoint_insert_left] at hs
    rw [tens_eq_site_mul g U]
    refine (h g hs.1 (U g)).mul_right (ih hs.2 _ fun i hi => ?_)
    rcases eq_or_ne i g with rfl | hig
    · simp
    · simpa [hig] using hU i (by simp [hig, hi])

/-- The predicate `LocalOn` is the usual support: `O` is local on `Z` exactly if it is `M ⊗ 1` for an operator
`M` on the groups in `Z`. -/
theorem localOn_iff_kronecker {Z : Finset G} {O : GOp R} :
    LocalOn Z O ↔ ∃ M : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ,
      O = (M ⊗ₖ (1 : Matrix (∀ g : {g // g ∉ Z}, R g) (∀ g : {g // g ∉ Z}, R g) ℂ)).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ Z) R) (Equiv.piEquivPiSubtypeProd (· ∈ Z) R) := by
  set e := Equiv.piEquivPiSubtypeProd (· ∈ Z) R with he
  have hsub : ∀ A B : Matrix ((∀ g : {g // g ∈ Z}, R g) × (∀ g : {g // g ∉ Z}, R g)) _ ℂ,
      (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := fun A B =>
    (submatrix_mul_equiv A B e e e).symm
  constructor
  · intro h
    obtain ⟨M, hM⟩ := exists_eq_kronecker_one (W := O.submatrix e.symm e.symm) fun N => by
      rw [matrix_eq_sum_single N]
      have h1 : ∀ i j, Commute (O.submatrix e.symm e.symm)
          ((1 : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ) ⊗ₖ single i j (N i j)) := by
        intro i j
        -- a matrix unit outside `Z` is a product operator
        let U : ∀ g, Matrix (R g) (R g) ℂ := fun g =>
          if hg : g ∈ Z then 1 else single (i ⟨g, hg⟩) (j ⟨g, hg⟩) 1
        have h2 := h.commute_tens Zᶜ disjoint_compl_left U fun g hg => dif_pos (by simpa using hg)
        have h3 : (tens U).submatrix e.symm e.symm =
            (1 : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ) ⊗ₖ single i j 1 := by
          ext ⟨a, c⟩ ⟨a', c'⟩
          rw [submatrix_apply, tens_apply, kroneckerMap_apply,
            ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Z)]
          congr 1
          · rw [one_apply]
            have h4 : ∀ g : {g // g ∈ Z}, U g (e.symm (a, c) g) (e.symm (a', c') g) =
                if a g = a' g then 1 else 0 := fun g => by
              simp [U, g.2, he, Equiv.piEquivPiSubtypeProd, one_apply]
            rw [prod_congr rfl fun g _ => h4 g, prod_ite_zero, prod_const_one]
            by_cases h5 : a = a'
            · rw [if_pos fun g _ => congrFun h5 g]; exact (if_pos h5).symm
            · rw [if_neg fun h6 => h5 (funext fun g => h6 g (@mem_univ _ (_) g))]; exact (if_neg h5).symm
          · rw [single_apply]
            have h4 : ∀ g : {g // g ∉ Z}, U g (e.symm (a, c) g) (e.symm (a', c') g) =
                if i g = c g ∧ j g = c' g then 1 else 0 := fun g => by
              simp [U, g.2, he, Equiv.piEquivPiSubtypeProd, single_apply]
            rw [prod_congr rfl fun g _ => h4 g, prod_ite_zero, prod_const_one]
            by_cases h5 : i = c ∧ j = c'
            · rw [if_pos fun g _ => ⟨congrFun h5.1 g, congrFun h5.2 g⟩]; exact (if_pos h5).symm
            · rw [if_neg fun h6 => h5 ⟨funext fun g => (h6 g (@mem_univ _ (_) g)).1,
                funext fun g => (h6 g (@mem_univ _ (_) g)).2⟩]
              exact (if_neg h5).symm
        have h5 : Commute (O.submatrix e.symm e.symm) ((tens U).submatrix e.symm e.symm) :=
          h2.map (Gibbs.renameOp e.symm)
        rw [h3] at h5
        have h6 : (1 : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ) ⊗ₖ
            single i j (N i j) = N i j • ((1 : Matrix _ _ ℂ) ⊗ₖ single i j 1) := by
          rw [← kronecker_smul]; simp
        rw [h6]
        exact h5.smul_right _
      have h7 : (1 : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ) ⊗ₖ
          (∑ i, ∑ j, single i j (N i j)) = ∑ i, ∑ j, (1 : Matrix _ _ ℂ) ⊗ₖ single i j (N i j) := by
        ext p q
        simp only [kroneckerMap_apply, Matrix.sum_apply, mul_sum]
      rw [h7]
      exact Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => h1 i j
    refine ⟨M, ?_⟩
    rw [← hM, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  · rintro ⟨M, rfl⟩ g hg u
    have h1 : site g u = ((1 : Matrix (∀ g : {g // g ∈ Z}, R g) (∀ g : {g // g ∈ Z}, R g) ℂ) ⊗ₖ
        (site (R := fun g : {g // g ∉ Z} => R g) ⟨g, hg⟩ u)).submatrix e e := by
      ext x y
      rw [submatrix_apply, kroneckerMap_apply, site_apply, site_apply, one_apply]
      have h2 : (∀ h, h ≠ g → x h = y h) ↔ (e x).1 = (e y).1 ∧
          ∀ h : {g // g ∉ Z}, h ≠ ⟨g, hg⟩ → (e x).2 h = (e y).2 h := by
        constructor
        · intro h
          exact ⟨funext fun i => h i fun h' => hg (h' ▸ i.2), fun i hi => h i fun h' => hi (Subtype.ext h')⟩
        · rintro ⟨h3, h4⟩ i hi
          by_cases hiZ : i ∈ Z
          · exact congrFun h3 ⟨i, hiZ⟩
          · exact h4 ⟨i, hiZ⟩ fun h' => hi (congrArg Subtype.val h')
      simp only [h2]
      by_cases h5 : (e x).1 = (e y).1
      · simp only [h5, true_and, if_true, one_mul]; rfl
      · simp only [h5, false_and, if_false, zero_mul]
    rw [Commute, SemiconjBy, h1, ← hsub, ← hsub, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp

/-- Relabeling of the groups as `A`, `B`, `C`. -/
def triHom : GOp R →⋆ₐ[ℂ]
    Matrix ((R a₀ × MidConf R a₀ c₀) × R c₀) ((R a₀ × MidConf R a₀ c₀) × R c₀) ℂ :=
  Gibbs.renameOp (tri R hac)

theorem triHom_apply (O : GOp R) : triHom hac O = O.submatrix (tri R hac) (tri R hac) := rfl

theorem exists_onAB {O : GOp R} (hO : O ∈ offAlg c₀) :
    ∃ L : Matrix (R a₀ × MidConf R a₀ c₀) (R a₀ × MidConf R a₀ c₀) ℂ, triHom hac O = onAB (R c₀) L := by
  refine exists_eq_kronecker_one fun M => ?_
  rw [← site_right_submatrix hac, ← triHom_apply]
  exact (mem_offAlg.mp hO M).map (triHom hac)

theorem exists_onBC {O : GOp R} (hO : O ∈ offAlg a₀) :
    ∃ L : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ, triHom hac O = onBC (R a₀) L := by
  let e : (R a₀ × MidConf R a₀ c₀) × R c₀ ≃ (MidConf R a₀ c₀ × R c₀) × R a₀ :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)
  let ψ := Gibbs.renameOp (ι := (R a₀ × MidConf R a₀ c₀) × R c₀) e.symm
  obtain ⟨L, hL⟩ := exists_eq_kronecker_one (W := ψ (triHom hac O)) fun M => by
    have h1 := ((mem_offAlg.mp hO M).map (triHom hac)).map ψ
    have h2 : ψ (triHom hac (site a₀ M)) =
        (1 : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ) ⊗ₖ M := by
      rw [triHom_apply, site_left_submatrix]
      ext ⟨⟨m, c⟩, a⟩ ⟨⟨m', c'⟩, a'⟩
      change onAB (R c₀) _ ((a, m), c) ((a', m'), c') = _
      rw [onAB_apply, kroneckerMap_apply, kroneckerMap_apply]
      simp only [one_apply, Prod.mk.injEq]
      by_cases h3 : c = c' <;> by_cases h4 : m = m' <;> simp [h3, h4]
    rwa [h2] at h1
  refine ⟨L, ?_⟩
  have h3 : triHom hac O = (ψ (triHom hac O)).submatrix e e := by
    change _ = ((triHom hac O).submatrix e.symm e.symm).submatrix e e
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  rw [h3, hL]
  rfl

theorem triHom_exp (O : GOp R) :
    triHom hac (NormedSpace.exp O) = NormedSpace.exp (triHom hac O) := by
  letI : NormedAlgebra ℚ (GOp R) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (triHom hac)
    (LinearMap.continuous_of_finiteDimensional (triHom (R := R) hac).toAlgHom.toLinearMap) O

theorem nu_triHom_le [∀ g, Nonempty (R g)] (O : GOp R) : nu (triHom hac O) ≤ gnu a₀ c₀ O := by
  haveI : Nonempty (R a₀) := inferInstance
  haveI : Nonempty (R c₀) := inferInstance
  refine le_csInf (orderedSpan_groups hac O) ?_
  rintro _ ⟨J, _, L, M, hL, hM, rfl, rfl⟩
  choose L' hL' using fun j => exists_onAB hac (hL j)
  choose M' hM' using fun j => exists_onBC hac (hM j)
  have e : triHom hac (∑ j, L j * M j) = ∑ j, onAB (R c₀) (L' j) * onBC (R a₀) (M' j) := by
    rw [map_sum]; exact sum_congr rfl fun j _ => by rw [map_mul, hL', hM']
  rw [e]
  refine (nu_sum_mul_le L' M').trans (sum_le_sum fun j _ => ?_)
  have h1 : ‖L' j‖ ≤ ‖L j‖ := by
    rw [← PressureIntegral.norm_onAB (C := R c₀) (L' j), ← hL']; exact norm_starAlgHom_le _ _
  have h2 : ‖M' j‖ ≤ ‖M j‖ := by
    rw [← PressureIntegral.norm_onBC (A := R a₀) (M' j), ← hM']; exact norm_starAlgHom_le _ _
  exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)

end Tri

theorem exp_neg_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (K : Matrix n n ℂ) :
    NormedSpace.exp (-(K.submatrix e e)) = (NormedSpace.exp (-K)).submatrix e e := by
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (Gibbs.renameOp e)
    (LinearMap.continuous_of_finiteDimensional (Gibbs.renameOp e).toAlgHom.toLinearMap) (-K)).symm

/-- The pressure does not depend on the labels of the basis. -/
theorem _root_.GibbsDepth.pressure_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (e : m ≃ n) (K : Matrix n n ℂ) : pressure (K.submatrix e e) = pressure K := by
  rw [pressure, pressure, exp_neg_submatrix]
  congr 2
  exact e.sum_comp fun i => (NormedSpace.exp (-K)) i i

open Gibbs (State)
open JointAreaLaws (left right)

/-- **Eqs. (144)–(146)** for the ordered norm on `ABC`: a quadratic bound with an exponential factor. The
number `r e` is at most the length of every chain of terms from the buffer part of `e` to `C`. -/
theorem log_nu_exp_le {ι : Type*} {E : Finset ι} {k : ι → GOp R} {Sp : ι → Finset G} {p : ι → ℝ} {κ : ℕ}
    {b : ℝ} [∀ g, Nonempty (R g)] (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      Connects Sp a₀ c₀ (Sp e \ {a₀}) l → r e ≤ l.length)
    {KL : Matrix (R a₀ × MidConf R a₀ c₀) (R a₀ × MidConf R a₀ c₀) ℂ}
    {KR : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (R c₀) KL + onBC (R a₀) KR = (∑ e ∈ E, k e).submatrix (tri R hac) (tri R hac)) (t : ℝ) :
    Real.log (nu (NormedSpace.exp (-(Complex.I * t) • (onAB (R c₀) KL + onBC (R a₀) KR)))) ≤
      (∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e), 24 * (κ * (κ + 1) * (1 + b)) * p e *
        Real.exp (-(r e / (16 * ((κ + 1) * (1 + b)))))) * t ^ 2 * Real.exp (Real.pi / 4 * |t|) := by
  haveI : Nonempty (∀ g, R g) := ⟨fun g => Classical.arbitrary (R g)⟩
  -- every chain has at least one step
  set r' : ι → ℕ := fun e => max (r e) 1 with hr'
  have hr1 : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → 1 ≤ r' e := fun e _ _ _ => le_max_right _ _
  have hr2 : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      Connects Sp a₀ c₀ (Sp e \ {a₀}) l → r' e ≤ l.length := fun e he ha hcard l hl hc => by
    refine max_le (hr e he ha hcard l hl hc) ?_
    cases l with
    | nil => exact absurd ⟨ha, (mem_sdiff.mp hc).1⟩ (h.ends e he)
    | cons f l => simp
  have h0 := (PressureIntegral.exists_log_nu_le (C := R c₀) hL hR).1 t
  have h1 : NormedSpace.exp (-(Complex.I * t) • (onAB (R c₀) KL + onBC (R a₀) KR)) =
      triHom hac (NormedSpace.exp (-(Complex.I * t) • ∑ e ∈ E, k e)) := by
    rw [hK, ← triHom_apply, ← map_smul, triHom_exp]
  rw [h1] at h0 ⊢
  have h2 := (nu_triHom_le hac _).trans (gnu_exp_le_dist hac h hb hr1 hr2 t)
  refine ((Real.log_le_log (one_pos.trans_le h0) h2).trans_eq (Real.log_exp _)).trans ?_
  gcongr with e he
  · obtain ⟨heE, -, hcard⟩ := mem_filter.mp he
    have hp0 : 0 ≤ p e := (piNorm_nonneg _).trans (h.cost e heE hcard)
    positivity
  · exact le_max_left (r e) 1

/-- **Lemma 8 (decay at each boundary term), Eq. (136), in groups.** The Hamiltonian `K = ∑ e ∈ E, k e` acts
on a tensor product of groups with arbitrary finite local spaces `R g`. `A` is the group `a₀`, `C` is the
group `c₀` and `B` consists of all other groups. The states `X` on `AB` and `Y` on `BC` only have the same
reduction to `B`. The hypotheses on the terms are in `Terms`: terms on a single group are arbitrary, and all
others act on at most `κ` groups, never on both ends, with `π(k e) ≤ p e` and `∑ p e ≤ b` at every group of
`B`. The sum is over the terms that meet both `A` and `B`, and `r e` is at most the length of every chain of
terms from the buffer part of `e` to `C`. The constants depend only on `κ`. -/
theorem _root_.GibbsDepth.buffer_decay_groups {ι : Type*} {E : Finset ι} {k : ι → GOp R}
    {Sp : ι → Finset G} {p : ι → ℝ} {κ : ℕ} {b : ℝ} (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b)
    (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      Connects Sp a₀ c₀ (Sp e \ {a₀}) l → r e ≤ l.length)
    {KL : Matrix (R a₀ × MidConf R a₀ c₀) (R a₀ × MidConf R a₀ c₀) ℂ}
    {KR : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (R c₀) KL + onBC (R a₀) KR = (∑ e ∈ E, k e).submatrix (tri R hac) (tri R hac))
    (X : State (R a₀ × MidConf R a₀ c₀)) (Y : State (MidConf R a₀ c₀ × R c₀))
    (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (∑ e ∈ E, k e) ≤
      144 * (κ * (κ + 1)) * (1 + b) * ∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e),
        p e * Real.exp (-(r e / (16 * ((κ + 1) * (1 + b))))) := by
  obtain ⟨xa, xm⟩ := ThermalSeparability.nonempty_state X
  obtain ⟨-, yc⟩ := ThermalSeparability.nonempty_state Y
  haveI : ∀ g, Nonempty (R g) := fun g => ⟨tri R hac ((xa, xm), yc) g⟩
  have hD0 : 0 ≤ ∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e), 24 * (κ * (κ + 1) * (1 + b)) * p e *
      Real.exp (-(r e / (16 * ((κ + 1) * (1 + b))))) := sum_nonneg fun e he => by
    obtain ⟨heE, -, hcard⟩ := mem_filter.mp he
    have hp0 : 0 ≤ p e := (piNorm_nonneg _).trans (h.cost e heE hcard)
    positivity
  have hmain := pressure_le_of_quadratic hL hR X Y hXY hD0 fun t => log_nu_exp_le hac h hb hr hL hR hK t
  rw [hK, pressure_submatrix] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- A Hamiltonian of this form splits into a part on `AB` and a part on `BC`. -/
theorem exists_split {ι : Type*} {E : Finset ι} {k : ι → GOp R} {Sp : ι → Finset G} (hac : a₀ ≠ c₀)
    [∀ g, Nonempty (R g)] (herm : ∀ e ∈ E, (k e).IsHermitian) (supp : ∀ e ∈ E, LocalOn (Sp e) (k e))
    (ends : ∀ e ∈ E, ¬ (a₀ ∈ Sp e ∧ c₀ ∈ Sp e)) :
    ∃ (KL : Matrix (R a₀ × MidConf R a₀ c₀) (R a₀ × MidConf R a₀ c₀) ℂ)
      (KR : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ),
      KL.IsHermitian ∧ KR.IsHermitian ∧
      onAB (R c₀) KL + onBC (R a₀) KR = (∑ e ∈ E, k e).submatrix (tri R hac) (tri R hac) := by
  classical
  have hsum : ∀ P : ι → Prop, [DecidablePred P] → (∑ e ∈ E with P e, k e)ᴴ = ∑ e ∈ E with P e, k e :=
    fun P _ => by
      rw [conjTranspose_sum]
      exact sum_congr rfl fun e he => (herm e (mem_filter.mp he).1).eq
  obtain ⟨KL, hL⟩ := exists_onAB hac (O := ∑ e ∈ E with c₀ ∉ Sp e, k e) (sum_mem fun e he =>
    (supp e (mem_filter.mp he).1).mem_offAlg (mem_filter.mp he).2)
  obtain ⟨KR, hR⟩ := exists_onBC hac (O := ∑ e ∈ E with ¬ c₀ ∉ Sp e, k e) (sum_mem fun e he =>
    (supp e (mem_filter.mp he).1).mem_offAlg fun h =>
      ends e (mem_filter.mp he).1 ⟨h, not_not.mp (mem_filter.mp he).2⟩)
  have hinjL : ∀ M N : Matrix (R a₀ × MidConf R a₀ c₀) (R a₀ × MidConf R a₀ c₀) ℂ,
      onAB (R c₀) M = onAB (R c₀) N → M = N := fun M N h => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← PressureIntegral.norm_onAB (C := R c₀), map_sub, h, sub_self,
      norm_zero]
  have hinjR : ∀ M N : Matrix (MidConf R a₀ c₀ × R c₀) (MidConf R a₀ c₀ × R c₀) ℂ,
      onBC (R a₀) M = onBC (R a₀) N → M = N := fun M N h => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← PressureIntegral.norm_onBC (A := R a₀), map_sub, h, sub_self,
      norm_zero]
  refine ⟨KL, KR, hinjL _ _ ?_, hinjR _ _ ?_, ?_⟩
  · rw [Gibbs.embed_star, ← hL, ← Gibbs.embed_star, hsum]
  · rw [Gibbs.embed_star, ← hR, ← Gibbs.embed_star, hsum]
  · rw [← hL, ← hR, ← map_add, sum_filter_add_sum_filter_not, triHom_apply]

/-- **Lemma 8 for the Gibbs state itself**, in groups: the conditional mutual information `I(A : C | B)`
decays with the distance of each crossing term to `C`. -/
theorem _root_.GibbsDepth.buffer_cmi_decay_groups {ι : Type*} {E : Finset ι} {k : ι → GOp R}
    {Sp : ι → Finset G} {p : ι → ℝ} {κ : ℕ} {b : ℝ} (hac : a₀ ≠ c₀) (h : Terms a₀ c₀ E k Sp p κ b)
    (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, a₀ ∈ Sp e → 2 ≤ #(Sp e) → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      Connects Sp a₀ c₀ (Sp e \ {a₀}) l → r e ≤ l.length) (σ : State (∀ g, R g))
    (hσ : σ.mat = (trace (NormedSpace.exp (-∑ e ∈ E, k e)))⁻¹ • NormedSpace.exp (-∑ e ∈ E, k e)) :
    ThermalSeparability.conditional (σ.relabel (tri R hac)) ≤
      144 * (κ * (κ + 1)) * (1 + b) * ∑ e ∈ E with a₀ ∈ Sp e ∧ 2 ≤ #(Sp e),
        p e * Real.exp (-(r e / (16 * ((κ + 1) * (1 + b))))) := by
  obtain ⟨x⟩ := ThermalSeparability.nonempty_state σ
  haveI : ∀ g, Nonempty (R g) := fun g => ⟨x g⟩
  obtain ⟨KL, KR, hL, hR, hK⟩ := exists_split hac h.herm h.supp h.ends
  have h1 := conditional_eq_freeValue_sub_pressure hL hR (σ.relabel (tri R hac)) (by
    rw [Gibbs.State.relabel_mat, hσ, hK, ← triHom_apply, ← triHom_apply, ← map_neg, ← triHom_exp,
      map_smul]
    congr 2
    exact ((tri R hac).sum_comp fun i => (NormedSpace.exp (-∑ e ∈ E, k e)) i i).symm)
  rw [h1, hK, pressure_submatrix]
  exact buffer_decay_groups hac h hb hr hL hR hK _ _ (ThermalSeparability.same_middle _).symm

end Groups

/-! ## Relabeling the three systems -/

section Relabel
open Gibbs (State)
open JointAreaLaws (S left right)
variable {A B C A' B' C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
  (eA : A' ≃ A) (eB : B' ≃ B) (eC : C' ≃ C)

theorem right_relabel (X : State (A × B)) :
    (right (X.relabel (eA.prodCongr eB))).mat = ((right X).relabel eB).mat := by
  rw [JointAreaLaws.right_mat, State.relabel_mat, State.relabel_mat, JointAreaLaws.right_mat]
  ext i j
  exact eA.sum_comp fun a => X.mat (a, eB i) (a, eB j)

theorem left_relabel (Y : State (B × C)) :
    (left (Y.relabel (eB.prodCongr eC))).mat = ((left Y).relabel eB).mat := by
  rw [JointAreaLaws.left_mat, State.relabel_mat, State.relabel_mat, JointAreaLaws.left_mat]
  ext i j
  exact eC.sum_comp fun c => Y.mat (eB i, c) (eB j, c)

theorem freeValue_relabel (KL : Matrix (A × B) (A × B) ℂ) (KR : Matrix (B × C) (B × C) ℂ)
    (X : State (A × B)) (Y : State (B × C)) :
    freeValue (KL.submatrix (eA.prodCongr eB) (eA.prodCongr eB))
      (KR.submatrix (eB.prodCongr eC) (eB.prodCongr eC)) (X.relabel (eA.prodCongr eB))
      (Y.relabel (eB.prodCongr eC)) = freeValue KL KR X Y := by
  rw [freeValue, freeValue, JointAreaLaws.S_relabel, JointAreaLaws.S_relabel, State.relabel_mean,
    State.relabel_mean, JointAreaLaws.S_congr (right_relabel eA eB X), JointAreaLaws.S_relabel]

theorem onAB_relabel (KL : Matrix (A × B) (A × B) ℂ) :
    onAB C' (KL.submatrix (eA.prodCongr eB) (eA.prodCongr eB)) =
      (onAB C KL).submatrix ((eA.prodCongr eB).prodCongr eC) ((eA.prodCongr eB).prodCongr eC) := by
  ext ⟨i, c⟩ ⟨j, c'⟩
  rw [submatrix_apply]
  change _ = onAB C KL (eA.prodCongr eB i, eC c) (eA.prodCongr eB j, eC c')
  rw [onAB_apply, onAB_apply, submatrix_apply]
  simp only [eC.apply_eq_iff_eq]

theorem onBC_relabel (KR : Matrix (B × C) (B × C) ℂ) :
    onBC A' (KR.submatrix (eB.prodCongr eC) (eB.prodCongr eC)) =
      (onBC A KR).submatrix ((eA.prodCongr eB).prodCongr eC) ((eA.prodCongr eB).prodCongr eC) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [submatrix_apply]
  change _ = onBC A KR ((eA a, eB b), eC c) ((eA a', eB b'), eC c')
  rw [onBC_apply, onBC_apply, submatrix_apply]
  simp only [eA.apply_eq_iff_eq]
  rfl

end Relabel

/-! ## Spins -/

section Spins
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

section Coarse
variable {G : Type} [Fintype G] [DecidableEq G] (grp : V → G)

/-- The configurations of the spins that belong to the group `g`. -/
def Fib (grp : V → G) (q : ℕ) (g : G) : Type := Word {v : V // grp v = g} q

instance (g : G) : Fintype (Fib grp q g) := inferInstanceAs (Fintype (Word {v : V // grp v = g} q))

instance (g : G) : DecidableEq (Fib grp q g) :=
  inferInstanceAs (DecidableEq (Word {v : V // grp v = g} q))

instance [NeZero q] (g : G) : Nonempty (Fib grp q g) :=
  inferInstanceAs (Nonempty (Word {v : V // grp v = g} q))

/-- A configuration of all spins, read group by group. -/
def fiberEquiv (q : ℕ) : Word V q ≃ ∀ g, Fib grp q g where
  toFun x _ v := x v.1
  invFun f v := f (grp v) ⟨v, rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext g ⟨v, hv⟩
    subst hv; rfl

/-- An operator on the spins, as an operator on the groups. -/
def toGroups (q : ℕ) : Op V q →⋆ₐ[ℂ] GOp (Fib grp q) := Gibbs.renameOp (fiberEquiv grp q).symm

theorem toGroups_apply (A : Op V q) (f f' : ∀ g, Fib grp q g) :
    toGroups grp q A f f' = A ((fiberEquiv grp q).symm f) ((fiberEquiv grp q).symm f') := rfl

theorem localOn_toGroups {S : Finset V} {A : Op V q} (hA : SupportedOn S A) :
    LocalOn (S.image grp) (toGroups grp q A) := by
  intro g hg u
  -- the operator `u`, seen on the spins
  set W : Op V q := (site g u).submatrix (fiberEquiv grp q) (fiberEquiv grp q) with hW
  have h1 : SupportedOn (univ.filter fun v => grp v = g) W := by
    refine ⟨fun i j hij => ?_, fun i j i' j' hij hij' hi hj => ?_⟩
    · rw [hW, submatrix_apply, site_apply, if_neg]
      intro h
      refine hij fun v hv => ?_
      have hv' : grp v ≠ g := by simpa using hv
      exact congrFun (h (grp v) hv') ⟨v, rfl⟩
    · have e : ∀ i j : Word V q, AgreeOff (univ.filter fun v => grp v = g) i j →
          ∀ h, h ≠ g → fiberEquiv grp q i h = fiberEquiv grp q j h := fun i j hij h hh => by
        funext ⟨v, hv⟩
        exact hij v (by simp [hv, hh])
      rw [hW, submatrix_apply, submatrix_apply, site_apply, site_apply, if_pos (e i j hij),
        if_pos (e i' j' hij')]
      congr 1
      · funext ⟨v, hv⟩; exact hi v (by simp [hv])
      · funext ⟨v, hv⟩; exact hj v (by simp [hv])
  have h2 : toGroups grp q W = site g u := by
    ext f f'
    rw [toGroups_apply, hW, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h3 : Disjoint S (univ.filter fun v => grp v = g) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hg (mem_image.mpr ⟨v, hv, (mem_filter.mp hv').2⟩)
  rw [← h2]
  exact (hA.commute h1 h3).map (toGroups grp q)

/-- The one-site factors of a Weyl operator on `S`. -/
def weylFactor (S : Finset V) (w : S → Fin q × Fin q) (v : V) : Matrix (Fin q) (Fin q) ℂ :=
  if h : v ∈ S then siteWeyl (w ⟨v, h⟩) else 1

theorem weyl_eq_productOp (S : Finset V) (w : S → Fin q × Fin q) :
    weyl w = productOp (weylFactor S w) := by
  ext i j
  rw [weyl, embed_apply, productOp_apply]
  have h1 : ∏ v, weylFactor S w v (i v) (j v) =
      (∏ v : S, siteWeyl (w v) (i v) (j v)) * ∏ v ∈ Sᶜ, if i v = j v then (1 : ℂ) else 0 := by
    rw [← prod_mul_prod_compl S, ← prod_coe_sort S]
    congr 1
    · exact prod_congr rfl fun v _ => by rw [weylFactor, dif_pos v.2]
    · exact prod_congr rfl fun v hv => by
        rw [weylFactor, dif_neg (mem_compl.mp hv), one_apply]
  rw [h1, prod_ite_zero, prod_const_one]
  have h2 : AgreeOff S i j ↔ ∀ v ∈ Sᶜ, i v = j v := by simp [AgreeOff]
  by_cases h : AgreeOff S i j
  · rw [if_pos h, if_pos (h2.mp h), mul_one]; rfl
  · rw [if_neg h, if_neg fun h' => h (h2.mpr h'), mul_zero]

/-- The factor of a product operator on the spins of the group `g`. -/
def groupFactor (M : V → Matrix (Fin q) (Fin q) ℂ) (g : G) : Matrix (Fib grp q g) (Fib grp q g) ℂ :=
  productOp fun v : {v : V // grp v = g} => M v.1

/-- A product over the spins is a product over the groups. -/
theorem toGroups_productOp (M : V → Matrix (Fin q) (Fin q) ℂ) :
    toGroups grp q (productOp M) = tens (groupFactor grp M) := by
  ext f f'
  rw [toGroups_apply, productOp_apply, tens_apply, ← Fintype.prod_fiberwise grp]
  refine prod_congr rfl fun g _ => ?_
  rw [groupFactor, productOp_apply]
  refine prod_congr rfl fun v _ => ?_
  obtain ⟨v, rfl⟩ := v
  rfl

/-- **`π(k) ≤ q^{2|S|} ‖k‖`** for an operator on the spins in `S`. -/
theorem piNorm_toGroups_le {S : Finset V} {A : Op V q} (hA : SupportedOn S A) :
    piNorm (toGroups grp q A) ≤ (q : ℝ) ^ (2 * #S) * ‖A‖ := by
  have h1 := hA.sum_weyl
  have h2 : toGroups grp q A = ∑ w : S → Fin q × Fin q, weylCoeff A w •
      tens (groupFactor grp (weylFactor S w)) := by
    conv_lhs => rw [← h1]
    rw [map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul, weyl_eq_productOp, toGroups_productOp]
  refine (piNorm_le _ _ (fun w g => productOp_mem_unitary fun v => ?_) h2).trans
    (sum_norm_weylCoeff_le S A)
  unfold weylFactor
  split_ifs
  exacts [siteWeyl_mem_unitary _, one_mem _]

end Coarse

/-! ### The two ends and the buffer -/

section Ends
variable (A C : Finset V)

/-- The group of a spin. The end `A` is one group, the end `C` is one group, and every spin of the buffer
is its own group. -/
def endGroup (v : V) : Option (Option V) :=
  if v ∈ A then none else if v ∈ C then some none else some (some v)

/-- The buffer between the ends `A` and `C`. -/
abbrev buffer : Finset V := (A ∪ C)ᶜ

variable {A C} {v : V}

omit [Fintype V] in
theorem endGroup_eq_none : endGroup A C v = none ↔ v ∈ A := by
  unfold endGroup; split_ifs <;> simp_all

omit [Fintype V] in
theorem endGroup_eq_some_none : endGroup A C v = some none ↔ v ∉ A ∧ v ∈ C := by
  unfold endGroup; split_ifs <;> simp_all

omit [Fintype V] in
theorem endGroup_eq_some_some {u : V} : endGroup A C v = some (some u) ↔ v = u ∧ v ∉ A ∧ v ∉ C := by
  unfold endGroup; split_ifs <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem ends_ne : (none : Option (Option V)) ≠ some none := by simp

variable (A C) in
/-- The configurations of `A`, of the buffer `B = (A ∪ C)ᶜ` and of `C`, together a configuration of all
spins. -/
def spinTri (hAC : Disjoint A C) (q : ℕ) :
    (Word A q × Word (buffer A C) q) × Word C q ≃ Word V q where
  toFun p v := if h : v ∈ A then p.1.1 ⟨v, h⟩ else if h' : v ∈ C then p.2 ⟨v, h'⟩ else
    p.1.2 ⟨v, by simp [h, h']⟩
  invFun x := ((fun v => x v, fun v => x v), fun v => x v)
  left_inv p := by
    refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) (funext fun v => ?_)
    · simp
    · have h1 : v.1 ∉ A := fun h => (mem_compl.mp v.2) (mem_union_left _ h)
      have h2 : v.1 ∉ C := fun h => (mem_compl.mp v.2) (mem_union_right _ h)
      simp [h1, h2]
    · have h1 : v.1 ∉ A := disjoint_right.mp hAC v.2
      simp [h1]
  right_inv x := by
    funext v
    by_cases h : v ∈ A
    · simp [h]
    · by_cases h' : v ∈ C <;> simp [h, h']

/-- The configurations of `A` are the configurations of its group. -/
def endA (q : ℕ) : Word A q ≃ Fib (endGroup A C) q none where
  toFun x v := x ⟨v.1, endGroup_eq_none.mp v.2⟩
  invFun y v := y ⟨v.1, endGroup_eq_none.mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The configurations of `C` are the configurations of its group. -/
def endC (hAC : Disjoint A C) (q : ℕ) : Word C q ≃ Fib (endGroup A C) q (some none) where
  toFun x v := x ⟨v.1, (endGroup_eq_some_none.mp v.2).2⟩
  invFun y v := y ⟨v.1, endGroup_eq_some_none.mpr ⟨disjoint_right.mp hAC v.2, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mem_buffer_of_mid {g : Mid (none : Option (Option V)) (some none)} (hv : endGroup A C v = g.1) :
    v ∈ buffer A C := by
  have h1 := g.2.1
  have h2 := g.2.2
  rw [← hv] at h1 h2
  have h3 : v ∉ A := fun h => h1 (endGroup_eq_none.mpr h)
  have h4 : v ∉ C := fun h => h2 (endGroup_eq_some_none.mpr ⟨h3, h⟩)
  simp [h3, h4]

/-- The configurations of the buffer are the configurations of the other groups. -/
def endB (q : ℕ) : Word (buffer A C) q ≃ MidConf (Fib (endGroup A C) q) none (some none) where
  toFun x g v := x ⟨v.1, mem_buffer_of_mid v.2⟩
  invFun y v := y ⟨endGroup A C v.1, by
      have := mem_compl.mp v.2
      exact fun h => this (mem_union_left _ (endGroup_eq_none.mp h)), by
      have := mem_compl.mp v.2
      exact fun h => this (mem_union_right _ (endGroup_eq_some_none.mp h).2)⟩ ⟨v.1, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    have h : ∀ (g : Option (Option V)) (hg : g ≠ none ∧ g ≠ some none) (v : V)
        (hv : endGroup A C v = g), y ⟨endGroup A C v, hv ▸ hg⟩ ⟨v, rfl⟩ = y ⟨g, hg⟩ ⟨v, hv⟩ := by
      rintro _ hg v rfl; rfl
    funext g v
    exact h g.1 g.2 v.1 v.2

/-- Both identifications of the configurations agree. -/
theorem fiberEquiv_spinTri (hAC : Disjoint A C) (q : ℕ) (p : (Word A q × Word (buffer A C) q) × Word C q) :
    fiberEquiv (endGroup A C) q (spinTri A C hAC q p) =
      tri (Fib (endGroup A C) q) ends_ne (((endA q).prodCongr (endB q)).prodCongr (endC hAC q) p) := by
  funext g ⟨v, hv⟩
  change spinTri A C hAC q p v = _
  rcases g with _ | _ | u
  · rw [tri_left]
    have h : v ∈ A := endGroup_eq_none.mp hv
    exact dif_pos h
  · have h := endGroup_eq_some_none.mp hv
    refine Eq.trans ?_ (congrFun (tri_right (R := Fib (endGroup A C) q) ends_ne _) ⟨v, hv⟩).symm
    exact (dif_neg h.1).trans (dif_pos h.2)
  · obtain ⟨-, h1, h2⟩ := endGroup_eq_some_some.mp hv
    refine Eq.trans ?_ (congrFun (tri_mid (R := Fib (endGroup A C) q) ends_ne _
      ⟨some (some u), by simp, by simp⟩) ⟨v, hv⟩).symm
    exact (dif_neg h1).trans (dif_neg h2)

theorem submatrix_spinTri (hAC : Disjoint A C) (K : Op V q) :
    K.submatrix (spinTri A C hAC q) (spinTri A C hAC q) =
      ((toGroups (endGroup A C) q K).submatrix (tri (Fib (endGroup A C) q) ends_ne)
        (tri (Fib (endGroup A C) q) ends_ne)).submatrix
          (((endA q).prodCongr (endB q)).prodCongr (endC hAC q))
          (((endA q).prodCongr (endB q)).prodCongr (endC hAC q)) := by
  ext i j
  rw [submatrix_apply, submatrix_apply, submatrix_apply, ← fiberEquiv_spinTri, ← fiberEquiv_spinTri,
    toGroups_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The hypotheses of Lemma 8 for spins. Terms inside `A` or inside `C` are arbitrary. -/
structure SpinTerms {ι : Type*} (A C : Finset V) (E : Finset ι) (k : ι → Op V q) (S : ι → Finset V)
    (κ : ℕ) (b : ℝ) : Prop where
  herm : ∀ e ∈ E, (k e).IsHermitian
  supp : ∀ e ∈ E, SupportedOn (S e) (k e)
  ends : ∀ e ∈ E, Disjoint (S e) A ∨ Disjoint (S e) C
  card : ∀ e ∈ E, ¬ S e ⊆ A ∪ C → #(S e) ≤ κ
  incident : ∀ v, v ∉ A → v ∉ C → ∑ e ∈ E with v ∈ S e, ‖k e‖ ≤ b

/-- The terms in the list lead from the set `T` of spins to `C`: all of them avoid `A`, consecutive supports
intersect, starting with `T`, and the last one meets `C`. -/
def SpinConnects {ι : Type*} (S : ι → Finset V) (A C : Finset V) : Finset V → List ι → Prop
  | T, [] => ¬ Disjoint T C
  | T, e :: l => Disjoint (S e) A ∧ ¬ Disjoint T (S e) ∧ SpinConnects S A C (S e) l

omit [Fintype V] in
/-- A chain of groups that leads to `C` contains a chain of spins up to its first entry into `C`. -/
theorem exists_spinConnects {ι : Type*} {S : ι → Finset V} {E : Finset ι} (l : List ι) :
    ∀ {T : Finset V}, (∀ f ∈ l, f ∈ E) →
      Connects (fun e => (S e).image (endGroup A C)) none (some none) (T.image (endGroup A C)) l →
      ∃ l' : List ι, l'.length ≤ l.length ∧ (∀ f ∈ l', f ∈ E) ∧ SpinConnects S A C T l' := by
  induction l with
  | nil =>
    intro T _ h
    obtain ⟨v, hv, h1⟩ := mem_image.mp h
    exact ⟨[], le_rfl, by simp, Finset.not_disjoint_iff.mpr ⟨v, hv, (endGroup_eq_some_none.mp h1).2⟩⟩
  | cons f l ih =>
    intro T hE h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨g, hg, hg'⟩ := Finset.not_disjoint_iff.mp h2
    obtain ⟨v, hv, h4⟩ := mem_image.mp hg
    obtain ⟨u, hu, h5⟩ := mem_image.mp hg'
    rcases g with _ | _ | w
    · exact absurd hg' h1
    · exact ⟨[], Nat.zero_le _, by simp,
        Finset.not_disjoint_iff.mpr ⟨v, hv, (endGroup_eq_some_none.mp h4).2⟩⟩
    · have e1 := (endGroup_eq_some_some.mp h4).1
      have e2 := (endGroup_eq_some_some.mp h5).1
      obtain ⟨l', h6, h7, h8⟩ := ih (T := S f) (fun f hf => hE f (List.mem_cons_of_mem _ hf)) h3
      refine ⟨f :: l', by simpa using h6, ?_, ?_, ?_, h8⟩
      · rintro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [hE x List.mem_cons_self, h7 x hx]
      · refine Finset.disjoint_left.mpr fun x hx hxA => h1 ?_
        exact mem_image.mpr ⟨x, hx, endGroup_eq_none.mpr hxA⟩
      · exact Finset.not_disjoint_iff.mpr ⟨v, hv, by rw [e1, ← e2]; exact hu⟩

section Main
variable {ι : Type*} {E : Finset ι} {k : ι → Op V q} {S : ι → Finset V} {κ : ℕ} {b : ℝ}

omit [Fintype V] in
/-- Crossing from `A` into the rest means acting on at least two groups, one of which is `A`. -/
theorem crossing_iff (Z : Finset V) :
    (none ∈ Z.image (endGroup A C) ∧ 2 ≤ #(Z.image (endGroup A C))) ↔ ¬ Disjoint Z A ∧ ¬ Z ⊆ A := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, h3⟩ := mem_image.mp h1
    refine ⟨Finset.not_disjoint_iff.mpr ⟨v, hv, endGroup_eq_none.mp h3⟩, fun h4 => ?_⟩
    have h5 : Z.image (endGroup A C) ⊆ {none} := fun g hg => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
      exact mem_singleton.mpr (endGroup_eq_none.mpr (h4 hu))
    have := card_le_card h5
    simp at this
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv, hvA⟩ := Finset.not_disjoint_iff.mp h1
    obtain ⟨u, hu, huA⟩ := Finset.not_subset.mp h2
    have h3 : none ∈ Z.image (endGroup A C) := mem_image.mpr ⟨v, hv, endGroup_eq_none.mpr hvA⟩
    refine ⟨h3, ?_⟩
    refine Finset.one_lt_card.mpr ⟨none, h3, endGroup A C u, mem_image_of_mem _ hu, fun h4 => ?_⟩
    exact huA (endGroup_eq_none.mp h4.symm)

/-- A term on at least two groups meets the buffer. -/
theorem SpinTerms.not_subset (h : SpinTerms A C E k S κ b) {e : ι} (he : e ∈ E)
    (h2 : 2 ≤ #((S e).image (endGroup A C))) : ¬ S e ⊆ A ∪ C := by
  intro h1
  have h3 : ∃ g, (S e).image (endGroup A C) ⊆ {g} := by
    rcases h.ends e he with h4 | h4
    · refine ⟨some none, fun g hg => ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
      have h5 : u ∉ A := Finset.disjoint_left.mp h4 hu
      exact mem_singleton.mpr (endGroup_eq_some_none.mpr ⟨h5, (mem_union.mp (h1 hu)).resolve_left h5⟩)
    · refine ⟨none, fun g hg => ?_⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
      have h5 : u ∉ C := Finset.disjoint_left.mp h4 hu
      exact mem_singleton.mpr (endGroup_eq_none.mpr ((mem_union.mp (h1 hu)).resolve_right h5))
  obtain ⟨g, hg⟩ := h3
  have := card_le_card hg
  simp at this
  omega

/-- The terms of Lemma 8 for spins satisfy the hypotheses for groups. -/
theorem SpinTerms.terms [NeZero q] (h : SpinTerms A C E k S κ b) (hb : 0 ≤ b) :
    Terms none (some none) E (fun e => toGroups (endGroup A C) q (k e))
      (fun e => (S e).image (endGroup A C)) (fun e => (q : ℝ) ^ (2 * κ) * ‖k e‖) κ
      ((q : ℝ) ^ (2 * κ) * b) where
  herm e he := Gibbs.embed_hermitian _ (h.herm e he)
  supp e he := localOn_toGroups _ (h.supp e he)
  ends e he := by
    rintro ⟨h1, h2⟩
    obtain ⟨v, hv, h3⟩ := mem_image.mp h1
    obtain ⟨u, hu, h4⟩ := mem_image.mp h2
    rcases h.ends e he with h5 | h5
    · exact Finset.disjoint_left.mp h5 hv (endGroup_eq_none.mp h3)
    · exact Finset.disjoint_left.mp h5 hu (endGroup_eq_some_none.mp h4).2
  card e he h2 := card_image_le.trans (h.card e he (h.not_subset he h2))
  cost e he h2 := by
    refine (piNorm_toGroups_le _ (h.supp e he)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    exact pow_le_pow_right₀ hq (by have := h.card e he (h.not_subset he h2); omega)
  incident g h1 h2 := by
    have hQ : (0 : ℝ) ≤ (q : ℝ) ^ (2 * κ) := by positivity
    rcases g with _ | _ | v
    · exact absurd rfl h1
    · exact absurd rfl h2
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hQ
    by_cases hv : v ∉ A ∧ v ∉ C
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => norm_nonneg _)
        (h.incident v hv.1 hv.2)
      obtain ⟨heE, h3, -⟩ := mem_filter.mp he
      obtain ⟨u, hu, h4⟩ := mem_image.mp h3
      rw [(endGroup_eq_some_some.mp h4).1] at hu
      exact mem_filter.mpr ⟨heE, hu⟩
    · rw [sum_eq_zero fun e he => ?_]
      · exact hb
      obtain ⟨-, h3, -⟩ := mem_filter.mp he
      obtain ⟨u, hu, h4⟩ := mem_image.mp h3
      obtain ⟨rfl, h5, h6⟩ := endGroup_eq_some_some.mp h4
      exact absurd ⟨h5, h6⟩ hv

/-- The constant of Lemma 8 for spins with `q` levels and terms on at most `κ` spins. -/
def decayConst (q κ : ℕ) : ℝ := 144 * (κ + 1) ^ 2 * (q : ℝ) ^ (4 * κ)

/-- The rate of Lemma 8 for spins with `q` levels and terms on at most `κ` spins. -/
def decayRate (q κ : ℕ) : ℝ := 1 / (16 * (κ + 1) * (q : ℝ) ^ (2 * κ))

theorem decayConst_pos (q κ : ℕ) [NeZero q] : 0 < decayConst q κ := by
  have : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold decayConst; positivity

theorem decayRate_pos (q κ : ℕ) [NeZero q] : 0 < decayRate q κ := by
  have : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold decayRate; positivity

open Gibbs (State)
open JointAreaLaws (left right)

/-- The bound for groups, rewritten with the constants for spins. -/
theorem SpinTerms.bound_le [NeZero q] (hb : 0 ≤ b) (r : ι → ℕ) :
    144 * (κ * (κ + 1)) * (1 + (q : ℝ) ^ (2 * κ) * b) *
      ∑ e ∈ E with none ∈ (S e).image (endGroup A C) ∧ 2 ≤ #((S e).image (endGroup A C)),
        (q : ℝ) ^ (2 * κ) * ‖k e‖ *
          Real.exp (-(r e / (16 * ((κ + 1) * (1 + (q : ℝ) ^ (2 * κ) * b))))) ≤
    decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (S e) A ∧ ¬ S e ⊆ A,
      ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  set Q : ℝ := (q : ℝ) ^ (2 * κ) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hq
  have hQb : 1 + Q * b ≤ Q * (1 + b) := by nlinarith
  have e1 : (E.filter fun e => none ∈ (S e).image (endGroup A C) ∧ 2 ≤ #((S e).image (endGroup A C))) =
      E.filter fun e => ¬ Disjoint (S e) A ∧ ¬ S e ⊆ A :=
    filter_congr fun e _ => crossing_iff (S e)
  have e2 : decayConst q κ = 144 * (κ + 1) ^ 2 * (Q * Q) := by
    rw [decayConst, hQ, ← pow_add]; congr 2; ring
  rw [e1, e2, mul_sum, mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h1 : Real.exp (-(r e / (16 * ((κ + 1) * (1 + Q * b))))) ≤
      Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc decayRate q κ * (r e / (1 + b)) = r e / (16 * ((κ + 1) * (Q * (1 + b)))) := by
          rw [decayRate, ← hQ]; field_simp
      _ ≤ r e / (16 * ((κ + 1) * (1 + Q * b))) := by gcongr
  calc 144 * (κ * (κ + 1)) * (1 + Q * b) *
        (Q * ‖k e‖ * Real.exp (-(r e / (16 * ((κ + 1) * (1 + Q * b))))))
      ≤ 144 * ((κ + 1) * (κ + 1)) * (Q * (1 + b)) *
        (Q * ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b))))) := by
        gcongr
        linarith
    _ = _ := by ring

omit [Fintype V] in
/-- The distance hypothesis for spins implies the one for groups. -/
theorem chain_length_le {r : ℕ} {e : ι} (hr : ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects S A C (S e \ A) l → r ≤ l.length) (l : List ι) (hl : ∀ f ∈ l, f ∈ E)
    (hc : Connects (fun e => (S e).image (endGroup A C)) none (some none)
      ((S e).image (endGroup A C) \ {none}) l) : r ≤ l.length := by
  have h1 : (S e).image (endGroup A C) \ {none} = (S e \ A).image (endGroup A C) := by
    ext g
    simp only [mem_sdiff, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩
      exact ⟨v, ⟨hv, fun h' => h (endGroup_eq_none.mpr h')⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hvA⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, fun h => hvA (endGroup_eq_none.mp h)⟩
  rw [h1] at hc
  obtain ⟨l', h2, h3, h4⟩ := exists_spinConnects l hl hc
  exact (hr l' h3 h4).trans h2

/-- **Lemma 8 (decay at each boundary term), Eq. (136), for spins.** `A` and `C` are disjoint sets of spins
and `B = buffer A C` is the rest. The states `X` on `AB` and `Y` on `BC` only have the same reduction to `B`.
Terms inside `A` or inside `C` are arbitrary, no term meets both ends, terms that meet `B` act on at most `κ`
spins, and the terms at every spin of `B` have total norm at most `b`. For a term `e` that crosses from `A`
into `B`, `r e` is at most the number of interaction steps from its spins in `B` up to the first entry into
`C`. The constants depend only on `q` and `κ`. -/
theorem _root_.GibbsDepth.buffer_decay [NeZero q] (hAC : Disjoint A C) (h : SpinTerms A C E k S κ b)
    (hb : 0 ≤ b) {r : ι → ℕ} (hr : ∀ e ∈ E, ¬ Disjoint (S e) A → ¬ S e ⊆ A → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects S A C (S e \ A) l → r e ≤ l.length)
    {KL : Matrix (Word A q × Word (buffer A C) q) (Word A q × Word (buffer A C) q) ℂ}
    {KR : Matrix (Word (buffer A C) q × Word C q) (Word (buffer A C) q × Word C q) ℂ}
    (hL : KL.IsHermitian) (hR : KR.IsHermitian)
    (hK : onAB (Word C q) KL + onBC (Word A q) KR =
      (∑ e ∈ E, k e).submatrix (spinTri A C hAC q) (spinTri A C hAC q))
    (X : State (Word A q × Word (buffer A C) q)) (Y : State (Word (buffer A C) q × Word C q))
    (hXY : (right X).mat = (left Y).mat) :
    freeValue KL KR X Y - pressure (∑ e ∈ E, k e) ≤
      decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (S e) A ∧ ¬ S e ⊆ A,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ (2 * κ) * b := by positivity
  -- pass to the groups
  let eA := (endA (A := A) (C := C) q).symm
  let eB := (endB (A := A) (C := C) q).symm
  let eC := (endC hAC q).symm
  have h1 := buffer_decay_groups ends_ne (h.terms hb) hQ (r := r) (fun e he h2 h3 => by
      obtain ⟨h4, h5⟩ := (crossing_iff (S e)).mp ⟨h2, h3⟩
      exact fun l hl hc => chain_length_le (hr e he h4 h5) l hl hc)
    (KL := KL.submatrix (eA.prodCongr eB) (eA.prodCongr eB))
    (KR := KR.submatrix (eB.prodCongr eC) (eB.prodCongr eC)) (hL.submatrix _) (hR.submatrix _) (by
      rw [onAB_relabel eA eB eC, onBC_relabel eA eB eC, ← map_sum]
      have h2 := congrArg (fun M => M.submatrix ((eA.prodCongr eB).prodCongr eC)
        ((eA.prodCongr eB).prodCongr eC)) (hK.trans (submatrix_spinTri hAC _))
      refine h2.trans ?_
      ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
      simp [eA, eB, eC])
    (X.relabel (eA.prodCongr eB)) (Y.relabel (eB.prodCongr eC)) (by
      rw [right_relabel, left_relabel, State.relabel_mat, State.relabel_mat, hXY])
  rw [freeValue_relabel, ← map_sum] at h1
  have h3 : pressure (toGroups (endGroup A C) q (∑ e ∈ E, k e)) = pressure (∑ e ∈ E, k e) :=
    pressure_submatrix _ _
  rw [h3] at h1
  exact h1.trans (SpinTerms.bound_le hb r)

/-- A Hamiltonian without terms that meet both ends splits into a part on `AB` and a part on `BC`. -/
theorem exists_spin_split [NeZero q] (hAC : Disjoint A C) (h : SpinTerms A C E k S κ b) (hb : 0 ≤ b) :
    ∃ (KL : Matrix (Word A q × Word (buffer A C) q) (Word A q × Word (buffer A C) q) ℂ)
      (KR : Matrix (Word (buffer A C) q × Word C q) (Word (buffer A C) q × Word C q) ℂ),
      KL.IsHermitian ∧ KR.IsHermitian ∧ onAB (Word C q) KL + onBC (Word A q) KR =
        (∑ e ∈ E, k e).submatrix (spinTri A C hAC q) (spinTri A C hAC q) := by
  have ht := h.terms hb
  obtain ⟨KL, KR, hL, hR, hK⟩ := exists_split (R := Fib (endGroup A C) q) ends_ne ht.herm ht.supp ht.ends
  let eA := endA (A := A) (C := C) q
  let eB := endB (A := A) (C := C) q
  let eC := endC hAC q
  refine ⟨KL.submatrix (eA.prodCongr eB) (eA.prodCongr eB), KR.submatrix (eB.prodCongr eC) (eB.prodCongr eC),
    hL.submatrix _, hR.submatrix _, ?_⟩
  rw [onAB_relabel eA eB eC, onBC_relabel eA eB eC, submatrix_spinTri, map_sum, ← hK]
  rfl

/-- **Lemma 8 for the Gibbs state itself**, for spins: the conditional mutual information `I(A : C | B)` of
the state `e^{-K} / Tr e^{-K}` obeys the bound (136). -/
theorem _root_.GibbsDepth.buffer_cmi_decay [NeZero q] (hAC : Disjoint A C)
    (h : SpinTerms A C E k S κ b) (hb : 0 ≤ b) {r : ι → ℕ}
    (hr : ∀ e ∈ E, ¬ Disjoint (S e) A → ¬ S e ⊆ A → ∀ l : List ι, (∀ f ∈ l, f ∈ E) →
      SpinConnects S A C (S e \ A) l → r e ≤ l.length)
    (σ : State (Word V q))
    (hσ : σ.mat = (trace (NormedSpace.exp (-∑ e ∈ E, k e)))⁻¹ • NormedSpace.exp (-∑ e ∈ E, k e)) :
    ThermalSeparability.conditional (σ.relabel (spinTri A C hAC q)) ≤
      decayConst q κ * (1 + b) * ∑ e ∈ E with ¬ Disjoint (S e) A ∧ ¬ S e ⊆ A,
        ‖k e‖ * Real.exp (-(decayRate q κ * (r e / (1 + b)))) := by
  obtain ⟨KL, KR, hL, hR, hK⟩ := exists_spin_split hAC h hb
  have h1 := conditional_eq_freeValue_sub_pressure hL hR (σ.relabel (spinTri A C hAC q)) (by
      have h2 : trace ((NormedSpace.exp (-∑ e ∈ E, k e)).submatrix (spinTri A C hAC q)
          (spinTri A C hAC q)) = trace (NormedSpace.exp (-∑ e ∈ E, k e)) :=
        (spinTri A C hAC q).sum_comp fun i => (NormedSpace.exp (-∑ e ∈ E, k e)) i i
      rw [State.relabel_mat, hσ, hK, exp_neg_submatrix, h2]
      rfl)
  rw [h1, hK, pressure_submatrix]
  exact buffer_decay hAC h hb hr hL hR hK _ _ (ThermalSeparability.same_middle _).symm

end Main
end Ends

end Spins

end BufferDecay

open BufferDecay
open Gibbs (State)

/-- **Lemma 8 on the torus.** Take the Gibbs state (1) of an interaction with terms on at most `κ` sites, and
two disjoint regions `A` and `C` such that no term meets both. Then `I(A : C | B)` obeys (136) with
`b = β J`. -/
theorem buffer_cmi_decay_torus {L q r₀ κ : ℕ} [NeZero L] [NeZero q] {J β : ℝ} (H : Interaction L q r₀ J)
    (hβ : 0 ≤ β) {A C : Finset (Site L)} (hAC : Disjoint A C)
    (hends : ∀ Z, H.term Z ≠ 0 → Disjoint Z A ∨ Disjoint Z C) (hκ : ∀ Z, H.term Z ≠ 0 → #Z ≤ κ)
    {r : Finset (Site L) → ℕ}
    (hr : ∀ Z, H.term Z ≠ 0 → ¬ Disjoint Z A → ¬ Z ⊆ A → ∀ l : List (Finset (Site L)),
      (∀ Y ∈ l, H.term Y ≠ 0) → SpinConnects id A C (Z \ A) l → r Z ≤ l.length)
    (σ : State (Word (Site L) q)) (hσ : σ.mat = H.gibbs β) :
    ThermalSeparability.conditional (σ.relabel (spinTri A C hAC q)) ≤
      decayConst q κ * (1 + β * J) * ∑ Z : Finset (Site L) with ¬ Disjoint Z A ∧ ¬ Z ⊆ A,
        β * ‖H.term Z‖ * Real.exp (-(decayRate q κ * (r Z / (1 + β * J)))) := by
  classical
  have hJ : 0 ≤ J := (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength 0)
  have hn : ∀ Z, ‖(β : ℂ) • H.term Z‖ = β * ‖H.term Z‖ := fun Z => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
  have hsum : ∑ Z : Finset (Site L) with H.term Z ≠ 0, (β : ℂ) • H.term Z = (β : ℂ) • H.energy := by
    rw [Interaction.energy, smul_sum]
    exact sum_filter_of_ne fun Z _ h h' => h (by rw [h', smul_zero])
  have h : SpinTerms A C (univ.filter fun Z => H.term Z ≠ 0) (fun Z => (β : ℂ) • H.term Z) id κ
      (β * J) := by
    refine ⟨fun Z _ => ?_, fun Z _ => (H.support Z).smul _, fun Z hZ => hends Z (mem_filter.mp hZ).2,
      fun Z hZ _ => hκ Z (mem_filter.mp hZ).2, fun v _ _ => ?_⟩
    · rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq]; simp
    · simp only [hn, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (H.strength v)) hβ
      exact sum_le_sum_of_subset_of_nonneg (fun Z hZ => by simp at hZ ⊢; exact hZ.2)
        fun _ _ _ => norm_nonneg _
  have h1 := buffer_cmi_decay hAC h (by positivity) (r := r) (fun Z hZ h2 h3 l hl hc =>
    hr Z (mem_filter.mp hZ).2 h2 h3 l (fun Y hY => (mem_filter.mp (hl Y hY)).2) hc) σ
    (by rw [hsum]; exact hσ)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · simp only [hn]
    exact sum_le_sum_of_subset_of_nonneg (fun Z hZ => by simp at hZ ⊢; exact hZ.2)
      fun _ _ _ => by positivity
  · have := decayConst_pos q κ
    positivity

end GibbsDepth
