import GibbsDepth.Gates
import GibbsDepth.Spectral
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 17.5: moving a change through a partial trace

Lemma 26. Let `G` be an ordered product of weak gates on a patch, and let `G₋` be the product without
the gates centered in the tile `D`. Put `F = G† G` and `F₋ = G₋† G₋`. A change of the input density on
a neighborhood `I` of `D` compensates for the deleted gates inside the partial trace over `I`.

* `prodDens Z ξ` is the tensor product of the one-site matrices `ξ x` over `x ∈ Z`, and `ptrace Z` is
  the partial trace over `Z` with the identity put back there. `near dist Z r` is a neighborhood of
  `Z`. `norm_ptrace_prodDens_mul_le`: the map `A ↦ Tr_Z (ξ_Z A)` is a contraction.
* `WeakList` collects the hypotheses on the list of gates: the sizes of Eq. (422) and the cone bounds.
* `inputTrace_step` is the substitution (431) at one site.
* `ratio` is a quotient `F' F⁻¹` of two Gram matrices. `supportedOn_ratio` bounds its support, and
  `sum_pieces` splits it into increments at each length.
* `rewrites_of_invariant` is the rewriting process, with the weighted bound (433).
* `Inv` is the invariant of the process, and `load` is the counting argument (435).
* `GibbsDepth.transport` is Lemma 26.

The paper always removes the site closest to `D`, and afterwards compares the supports at all radii.
Here a term carries a level `r`, which starts at `X/4`. All sites at depth less than `r` are removed.
If at most `X^(1/2)` sites are left, the term is kept. Otherwise the level increases by one. The
potential `load` counts the radii that the present support can still block. A step of cost `w`
increases it by at most a constant times `w X^(1/2)`, and every new level lowers it by `X^(1/2)`.
Thus a term within the budget never gets beyond the depth `3X/4`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace Transport

section Densities
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The tensor product of the one-site operators `ξ x` over `x ∈ Z`, with the identity elsewhere. -/
def prodDens (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) : Op V q :=
  productOp fun x => if x ∈ Z then ξ x else 1

/-- The partial trace over the spins in `Z`, with the identity put back there. -/
def ptrace (Z : Finset V) : Op V q →ₗ[ℂ] Op V q := (q : ℂ) ^ #Z • expect Z

/-- `ξ x` is a one-site density for every `x ∈ Z`. -/
def IsDens (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ x ∈ Z, (ξ x).PosSemidef ∧ (ξ x).trace = 1

omit [Fintype V] [DecidableEq V] in
theorem IsDens.mono {Z Z' : Finset V} {ξ : V → Matrix (Fin q) (Fin q) ℂ} (h : IsDens Z' ξ)
    (hZ : Z ⊆ Z') : IsDens Z ξ := fun x hx => h x (hZ hx)

theorem ptrace_apply (Z : Finset V) (A : Op V q) : ptrace Z A = (q : ℂ) ^ #Z • expect Z A := rfl

/-! ### Product operators on a region -/

section Dens
variable {Z Z' S : Finset V} {ξ : V → Matrix (Fin q) (Fin q) ℂ}

theorem prodDens_apply (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) (i j : Word V q) :
    prodDens Z ξ i j = if AgreeOff Z i j then ∏ x ∈ Z, ξ x (i x) (j x) else 0 := by
  rw [prodDens, productOp_apply]
  split_ifs with h
  · rw [← prod_subset (subset_univ Z) fun x _ hx => by
      rw [if_neg hx, h x hx, one_apply_eq]]
    exact prod_congr rfl fun x hx => by rw [if_pos hx]
  · obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨hxZ, hne⟩ := Classical.not_imp.mp hx
    exact prod_eq_zero (mem_univ x) (by rw [if_neg hxZ, one_apply_ne hne])

theorem supportedOn_prodDens (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    SupportedOn Z (prodDens Z ξ) where
  zero i j h := by rw [prodDens_apply, if_neg h]
  same i j i' j' h h' hi hj := by
    rw [prodDens_apply, prodDens_apply, if_pos h, if_pos h']
    exact prod_congr rfl fun x hx => by rw [hi x hx, hj x hx]

theorem prodDens_empty (ξ : V → Matrix (Fin q) (Fin q) ℂ) : prodDens ∅ ξ = 1 := by
  simp only [prodDens, notMem_empty, if_false]
  exact productOp_one

theorem prodDens_congr {ξ' : V → Matrix (Fin q) (Fin q) ℂ} (h : ∀ x ∈ Z, ξ x = ξ' x) :
    prodDens Z ξ = prodDens Z ξ' :=
  congrArg productOp (funext fun x => by
    by_cases hx : x ∈ Z
    · rw [if_pos hx, if_pos hx, h x hx]
    · rw [if_neg hx, if_neg hx])

theorem prodDens_mul_prodDens (h : Disjoint Z Z') (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens Z ξ * prodDens Z' ξ = prodDens (Z ∪ Z') ξ := by
  rw [prodDens, prodDens, productOp_mul]
  refine congrArg productOp (funext fun x => ?_)
  by_cases hx : x ∈ Z
  · simp [hx, disjoint_left.mp h hx]
  · by_cases hx' : x ∈ Z' <;> simp [hx, hx']

theorem prodDens_mul_sdiff (h : S ⊆ Z) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens S ξ * prodDens (Z \ S) ξ = prodDens Z ξ := by
  rw [prodDens_mul_prodDens disjoint_sdiff, union_sdiff_of_subset h]

theorem prodDens_sdiff_mul (h : S ⊆ Z) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens (Z \ S) ξ * prodDens S ξ = prodDens Z ξ := by
  rw [prodDens_mul_prodDens sdiff_disjoint, sdiff_union_of_subset h]

theorem prodDens_conjTranspose (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    (prodDens Z ξ)ᴴ = prodDens Z fun x => (ξ x)ᴴ := by
  rw [prodDens, productOp_conjTranspose]
  refine congrArg productOp (funext fun x => ?_)
  split_ifs
  exacts [rfl, conjTranspose_one]

theorem prodDens_isHermitian (h : IsDens Z ξ) : (prodDens Z ξ).IsHermitian := by
  rw [IsHermitian, prodDens_conjTranspose]
  exact prodDens_congr fun x hx => (h x hx).1.isHermitian

theorem prodDens_mul (Z : Finset V) (ξ ξ' : V → Matrix (Fin q) (Fin q) ℂ) :
    prodDens Z ξ * prodDens Z ξ' = prodDens Z fun x => ξ x * ξ' x := by
  rw [prodDens, prodDens, productOp_mul]
  refine congrArg productOp (funext fun x => ?_)
  split_ifs
  exacts [rfl, Matrix.one_mul 1]

theorem trace_prodDens (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) :
    trace (prodDens Z ξ) = (∏ x ∈ Z, trace (ξ x)) * (q : ℂ) ^ #Zᶜ := by
  have h : trace (prodDens Z ξ) = ∏ x, trace (if x ∈ Z then ξ x else 1) := by
    simp only [trace, diag_apply, prodDens, productOp_apply]
    exact (Fintype.prod_sum fun x z => (if x ∈ Z then ξ x else 1) z z).symm
  rw [h, ← prod_mul_prod_compl Z]
  congr 1
  · exact prod_congr rfl fun x hx => by rw [if_pos hx]
  · rw [prod_congr rfl fun x hx => by rw [if_neg (mem_compl.mp hx), trace_one, Fintype.card_fin],
      prod_const]

/-- The one-site factors bound the norm of the product. -/
theorem norm_prodDens_le (Z : Finset V) (ξ : V → Matrix (Fin q) (Fin q) ℂ) (h : ∀ x ∈ Z, ‖ξ x‖ ≤ 1) :
    ‖prodDens Z ξ‖ ≤ 1 := by
  induction Z using Finset.induction_on with
  | empty =>
    rw [prodDens_empty]
    exact norm_one_submatrix_le Function.injective_id
  | insert x Z hx ih =>
    have h1 : ‖prodDens {x} ξ‖ ≤ 1 := by
      have e : prodDens {x} ξ = embed {x} ((ξ x).submatrix (fun w : ({x} : Finset V) → Fin q =>
          w ⟨x, mem_singleton_self x⟩) fun w => w ⟨x, mem_singleton_self x⟩) := by
        ext i j
        rw [prodDens_apply, embed_apply, prod_singleton]
        rfl
      rw [e]
      have hinj : Function.Injective fun w : ({x} : Finset V) → Fin q =>
          w ⟨x, mem_singleton_self x⟩ := fun w w' hw => funext fun y => by
        obtain ⟨y, hy⟩ := y
        obtain rfl := mem_singleton.mp hy
        exact hw
      exact (norm_embed_le _).trans ((norm_submatrix_le _ hinj hinj).trans
        (h x (mem_insert_self x Z)))
    rw [insert_eq, ← prodDens_mul_prodDens (disjoint_singleton_left.mpr hx)]
    exact (norm_mul_le _ _).trans (mul_le_one₀ h1 (norm_nonneg _)
      (ih fun y hy => h y (mem_insert_of_mem hy)))

/-- A density matrix has norm at most one. -/
theorem norm_le_one_of_density {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : ρ.PosSemidef) (htr : ρ.trace = 1) : ‖ρ‖ ≤ 1 := by
  have hsum : ∑ i, h.1.eigenvalues i = 1 := by
    have h1 := h.1.trace_eq_sum_eigenvalues
    rw [htr] at h1
    simpa using (congrArg Complex.re h1).symm
  rw [← CkgGap.hermFn_eq_spectral h.1]
  refine norm_hermFn_le h.1 zero_le_one fun i => ?_
  rw [id, abs_of_nonneg (h.eigenvalues_nonneg i), ← hsum]
  exact single_le_sum (fun j _ => h.eigenvalues_nonneg j) (mem_univ i)

theorem IsDens.norm_le (h : IsDens Z ξ) : ‖prodDens Z ξ‖ ≤ 1 :=
  norm_prodDens_le Z ξ fun x hx => norm_le_one_of_density (h x hx).1 (h x hx).2

/-- The trace over all sites of a normalized product is one. -/
theorem ptrace_prodDens (h : IsDens Z ξ) : ptrace Z (prodDens Z ξ) = 1 := by
  rcases isEmpty_or_nonempty (Word V q) with hV | ⟨⟨i⟩⟩
  · exact Subsingleton.elim _ _
  have h1 : SupportedOn ∅ (expect Z (prodDens Z ξ)) := by
    simpa using (supportedOn_prodDens Z ξ).expect Z
  rw [ptrace_apply, h1.eq_smul_one, trace_expect, trace_prodDens, prod_congr rfl fun x hx => (h x hx).2,
    prod_const_one, one_mul, smul_smul, ← card_add_card_compl Z, pow_add, mul_inv,
    mul_assoc _ _ ((q : ℂ) ^ #Zᶜ), inv_mul_cancel₀ (pow_card_ne_zero _ i), mul_one,
    mul_inv_cancel₀ (pow_card_ne_zero _ i), one_smul]

end Dens

end Densities

section PartialTrace
/-! ### The partial trace against a product density -/

open scoped Kronecker in
/-- A completely positive map is bounded by its value at the identity. -/
theorem norm_sum_conj_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    ‖∑ a, K a * A * (K a)ᴴ‖ ≤ ‖∑ a, K a * (K a)ᴴ‖ * ‖A‖ := by
  classical
  -- collect the matrices `K a` in one block row
  let R : Matrix n (ι × n) ℂ := of fun i p => K p.1 i p.2
  let φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (ι × n) (ι × n) ℂ :=
    { toFun := fun M => (1 : Matrix ι ι ℂ) ⊗ₖ M
      map_one' := one_kronecker_one
      map_mul' := fun M N => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_zero' := kronecker_zero _
      map_add' := fun M N => kronecker_add _ _ _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
          Algebra.algebraMap_eq_smul_one]
      map_star' := fun M => by
        rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker,
          conjTranspose_one] }
  have h1 : ∑ a, K a * A * (K a)ᴴ = R * φ A * Rᴴ := by
    ext i j
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
    congr 1
    rw [Fintype.sum_eq_single a fun b hb => sum_eq_zero fun l _ => by
      change K b i l * ((1 : Matrix ι ι ℂ) b a * A l k) = 0
      rw [one_apply_ne hb, zero_mul, mul_zero]]
    refine sum_congr rfl fun l _ => ?_
    change K a i l * A l k = K a i l * ((1 : Matrix ι ι ℂ) a a * A l k)
    rw [one_apply_eq, one_mul]
  have h2 : ∑ a, K a * (K a)ᴴ = R * Rᴴ := by
    ext i j
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
    rfl
  have h3 : ‖R * Rᴴ‖ = ‖Rᴴ‖ * ‖Rᴴ‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose]
  rw [h1, h2, h3]
  calc ‖R * φ A * Rᴴ‖ ≤ ‖R‖ * ‖φ A‖ * ‖Rᴴ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖Rᴴ‖ * ‖A‖ * ‖Rᴴ‖ := by
        rw [l2_opNorm_conjTranspose R]
        gcongr
        exact norm_starAlgHom_le φ A
    _ = ‖Rᴴ‖ * ‖Rᴴ‖ * ‖A‖ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {Z I S : Finset V} {A B F : Op V q}
  {ξ : V → Matrix (Fin q) (Fin q) ℂ}

/-- The partial trace over `Z` is cyclic for operators supported on `Z`. -/
theorem expect_mul_comm (hB : SupportedOn Z B) (A : Op V q) : expect Z (B * A) = expect Z (A * B) := by
  obtain ⟨M, rfl⟩ := hB.exists_embed
  ext i j
  rw [expect_apply, expect_apply]
  congr 2
  simp only [embed_mul_apply, mul_embed_apply, Function.restrict_updateFinset,
    Function.updateFinset_updateFinset_of_subset (subset_refl Z)]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _

theorem ptrace_mul_comm (hB : SupportedOn Z B) (A : Op V q) : ptrace Z (B * A) = ptrace Z (A * B) := by
  rw [ptrace_apply, ptrace_apply, expect_mul_comm hB]

/-- `A ↦ Tr_Z (ξ_Z A)` is a contraction for a product density `ξ`. -/
theorem norm_ptrace_prodDens_mul_le (h : IsDens Z ξ) (A : Op V q) : ‖ptrace Z (prodDens Z ξ * A)‖ ≤ ‖A‖ := by
  -- factor the density at each site
  have h0 : ∀ x, ∃ B : Matrix (Fin q) (Fin q) ℂ, x ∈ Z → ξ x = Bᴴ * B := fun x => by
    by_cases hx : x ∈ Z
    · exact ⟨CkgGap.hermFn (h x hx).1.1 Real.sqrt, fun _ => by
        rw [(CkgGap.hermFn_isHermitian _ _).eq, CkgGap.hermFn_sqrt_sq (h x hx).1]⟩
    · exact ⟨0, fun hx' => absurd hx' hx⟩
  choose B hB using h0
  set R := prodDens Z B with hR
  have h1 : prodDens Z ξ = Rᴴ * R := by
    rw [hR, prodDens_conjTranspose, prodDens_mul]
    exact prodDens_congr hB
  have hRs : SupportedOn Z Rᴴ := (supportedOn_prodDens Z B).conjTranspose
  have key : ∀ A : Op V q, ptrace Z (prodDens Z ξ * A) = ((q : ℂ) ^ #Z * ((q : ℂ) ^ (2 * #Z))⁻¹) •
      ∑ w : Z → Fin q × Fin q, weyl w * R * A * (weyl w * R)ᴴ := fun A => by
    rw [h1, Matrix.mul_assoc, ptrace_mul_comm hRs, ptrace_apply, ← average_weyl, smul_smul]
    congr 1
    exact sum_congr rfl fun w _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h2 := key 1
  rw [Matrix.mul_one, ptrace_prodDens h] at h2
  simp only [Matrix.mul_one] at h2
  rw [key A, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_conj_le _ A) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← norm_smul, ← h2]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_one_submatrix_le Function.injective_id)

/-- The one-site average `E_x A = Tr_x (ξ_x A)` of Eq. (430). -/
def siteAvg (ξ : V → Matrix (Fin q) (Fin q) ℂ) (x : V) (A : Op V q) : Op V q :=
  ptrace {x} (prodDens {x} ξ * A)

theorem norm_siteAvg_le {x : V} (h : IsDens {x} ξ) (A : Op V q) : ‖siteAvg ξ x A‖ ≤ ‖A‖ :=
  norm_ptrace_prodDens_mul_le h A

theorem supportedOn_siteAvg {x : V} (hx : x ∈ S) (hA : SupportedOn S A) :
    SupportedOn (S.erase x) (siteAvg ξ x A) := by
  rw [siteAvg, ptrace_apply, ← sdiff_singleton_eq_erase]
  exact ((((supportedOn_prodDens {x} ξ).mono (singleton_subset_iff.mpr hx)).mul hA).expect {x}).smul _

/-- `Tr_I (ξ_I A F)` as a linear map in `A`. -/
def inputTrace (I : Finset V) (F : Op V q) (ξ : V → Matrix (Fin q) (Fin q) ℂ) : Op V q →ₗ[ℂ] Op V q :=
  ptrace I ∘ₗ LinearMap.mulLeft ℂ (prodDens I ξ) ∘ₗ LinearMap.mulRight ℂ F

theorem inputTrace_apply (I : Finset V) (F : Op V q) (ξ : V → Matrix (Fin q) (Fin q) ℂ) (A : Op V q) :
    inputTrace I F ξ A = ptrace I (prodDens I ξ * (A * F)) := rfl

theorem norm_inputTrace_le (h : IsDens I ξ) (A : Op V q) : ‖inputTrace I F ξ A‖ ≤ ‖A‖ * ‖F‖ :=
  (norm_ptrace_prodDens_mul_le h _).trans (norm_mul_le _ _)

/-- The second identity in Eq. (430): a factor that misses `x` does not see `A - E_x A`. -/
theorem ptrace_sub_siteAvg {x : V} (hx : x ∈ I) (h : IsDens I ξ) (A : Op V q) {G : Op V q}
    (hG : SupportedOn {x}ᶜ G) : ptrace I (prodDens I ξ * ((A - siteAvg ξ x A) * G)) = 0 := by
  have hx1 : ({x} : Finset V) ⊆ I := singleton_subset_iff.mpr hx
  have hd : IsDens {x} ξ := h.mono hx1
  have hr : SupportedOn {x}ᶜ (prodDens (I \ {x}) ξ) := (supportedOn_prodDens _ ξ).mono fun y hy => by
    simpa using (mem_sdiff.mp hy).2
  -- the average is unital, so it fixes the operators that miss `x`
  have h1 : ptrace {x} (prodDens {x} ξ * siteAvg ξ x A) = siteAvg ξ x A := by
    have hs : SupportedOn {x}ᶜ (siteAvg ξ x A) := by
      rw [siteAvg, ptrace_apply]
      exact (supportedOn_expect {x} _).smul _
    rw [ptrace_apply, expect_mul_right _ hs, ← Matrix.smul_mul, ← ptrace_apply, ptrace_prodDens hd,
      Matrix.one_mul]
  have h2 : ptrace {x} (prodDens {x} ξ * (A - siteAvg ξ x A)) = 0 := by
    rw [Matrix.mul_sub, map_sub, h1, siteAvg, sub_self]
  have h3 : ptrace {x} (prodDens I ξ * ((A - siteAvg ξ x A) * G)) = 0 := by
    have e : prodDens I ξ * ((A - siteAvg ξ x A) * G) =
        prodDens (I \ {x}) ξ * (prodDens {x} ξ * (A - siteAvg ξ x A)) * G := by
      rw [← prodDens_sdiff_mul hx1]
      simp only [Matrix.mul_assoc]
    rw [e, ptrace_apply, expect_mul_mul hr hG, ← Matrix.smul_mul, ← Matrix.mul_smul, ← ptrace_apply,
      h2, Matrix.mul_zero, Matrix.zero_mul]
  rcases isEmpty_or_nonempty (Word V q) with hV | ⟨⟨i⟩⟩
  · exact Subsingleton.elim _ _
  have h4 : expect {x} (prodDens I ξ * ((A - siteAvg ξ x A) * G)) = 0 := by
    rw [ptrace_apply] at h3
    exact (smul_eq_zero.mp h3).resolve_left (pow_card_ne_zero _ i)
  have h5 := expect_expect I {x} (prodDens I ξ * ((A - siteAvg ξ x A) * G))
  rw [h4, map_zero, union_eq_left.mpr hx1] at h5
  rw [ptrace_apply, ← h5, smul_zero]

/-- The substitution (431), with the second factor split into finitely many pieces. -/
theorem inputTrace_step {x : V} (hx : x ∈ I) (h : IsDens I ξ) {Fi G : Op V q} (hF : Fi * F = 1)
    (hG : SupportedOn {x}ᶜ G) {ι : Type*} {s : Finset ι} {K : ι → Op V q}
    (hK : ∑ i ∈ s, K i = 1 - G * Fi) (A : Op V q) :
    inputTrace I F ξ A = inputTrace I F ξ (siteAvg ξ x A) +
      ∑ i ∈ s, inputTrace I F ξ ((A - siteAvg ξ x A) * K i) := by
  rw [← map_sum, ← Matrix.mul_sum, hK, Matrix.mul_sub, Matrix.mul_one, map_sub, map_sub,
    inputTrace_apply I F ξ ((A - siteAvg ξ x A) * (G * Fi)), Matrix.mul_assoc _ (G * Fi) F,
    Matrix.mul_assoc G Fi F, hF, Matrix.mul_one, ptrace_sub_siteAvg hx h A hG]
  abel

/-! ### The Hermitian part -/

/-- The Hermitian part of a matrix. -/
def hermPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℂ) • (A + Aᴴ)

theorem hermPart_isHermitian {n : Type*} (A : Matrix n n ℂ) : (hermPart A).IsHermitian := by
  rw [IsHermitian, hermPart, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm Aᴴ]
  congr 1
  simp

theorem norm_hermPart_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖hermPart A‖ ≤ ‖A‖ := by
  rw [hermPart, norm_smul]
  have h := norm_add_le A Aᴴ
  rw [l2_opNorm_conjTranspose] at h
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

theorem hermPart_eq_self {n : Type*} {A : Matrix n n ℂ} (h : A.IsHermitian) : hermPart A = A := by
  rw [hermPart, h.eq, ← two_smul ℂ A, smul_smul]
  norm_num

theorem hermPart_add {n : Type*} (A B : Matrix n n ℂ) : hermPart (A + B) = hermPart A + hermPart B := by
  simp only [hermPart, conjTranspose_add, ← smul_add]
  congr 1
  abel

theorem hermPart_sub {n : Type*} (A B : Matrix n n ℂ) : hermPart (A - B) = hermPart A - hermPart B := by
  simp only [hermPart, conjTranspose_sub, ← smul_sub]
  congr 1
  abel

theorem hermPart_sum {n ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) :
    hermPart (∑ i ∈ s, A i) = ∑ i ∈ s, hermPart (A i) := by
  simp only [hermPart, conjTranspose_sum, ← smul_sum, sum_add_distrib]

theorem supportedOn_hermPart (hA : SupportedOn S A) : SupportedOn S (hermPart A) :=
  (hA.add hA.conjTranspose).smul _

/-- Taking the Hermitian part of a term commutes with the partial trace over `I`. The Hermitian part
of `ξ_I A` is `V ⊗ ξ_{I \ S}`, where `V` is the Hermitian part of `ξ_S A`. -/
theorem ptrace_hermPart (h : IsDens I ξ) (hF : F.IsHermitian) (hS : S ⊆ I) (hA : SupportedOn S A) :
    ptrace I (hermPart (prodDens S ξ * A) * prodDens (I \ S) ξ * F) = hermPart (inputTrace I F ξ A) := by
  have hr := supportedOn_prodDens (I \ S) ξ
  have h1 : hermPart (prodDens S ξ * A) * prodDens (I \ S) ξ = hermPart (prodDens I ξ * A) := by
    have e1 : prodDens S ξ * A * prodDens (I \ S) ξ = prodDens I ξ * A := by
      rw [Matrix.mul_assoc, hA.mul_comm hr disjoint_sdiff, ← Matrix.mul_assoc, prodDens_mul_sdiff hS]
    have e2 : (prodDens S ξ * A)ᴴ * prodDens (I \ S) ξ = (prodDens I ξ * A)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, (prodDens_isHermitian (h.mono hS)).eq,
        (prodDens_isHermitian h).eq, Matrix.mul_assoc, prodDens_mul_sdiff hS]
    rw [Transport.hermPart, Matrix.smul_mul, Matrix.add_mul, e1, e2]
    rfl
  have h2 : SupportedOn I (prodDens I ξ * A)ᴴ :=
    ((supportedOn_prodDens I ξ).mul (hA.mono hS)).conjTranspose
  have h3 : ptrace I ((prodDens I ξ * A)ᴴ * F) = (inputTrace I F ξ A)ᴴ := by
    rw [ptrace_mul_comm h2, inputTrace_apply, ptrace_apply, ptrace_apply, conjTranspose_smul,
      ← expect_conjTranspose]
    congr 1
    · simp
    · rw [← Matrix.mul_assoc, conjTranspose_mul (prodDens I ξ * A) F, hF.eq]
  rw [h1, Transport.hermPart, Matrix.smul_mul, Matrix.add_mul, map_smul, map_add, h3,
    Matrix.mul_assoc]
  rfl

theorem ptrace_prodDens_isHermitian (h : IsDens I ξ) (hF : F.IsHermitian) :
    (ptrace I (prodDens I ξ * F)).IsHermitian := by
  rw [IsHermitian, ptrace_mul_comm (supportedOn_prodDens I ξ), ptrace_apply, conjTranspose_smul,
    ← expect_conjTranspose, conjTranspose_mul, hF.eq, (prodDens_isHermitian h).eq, ← ptrace_apply,
    ← ptrace_mul_comm (supportedOn_prodDens I ξ)]
  rw [ptrace_apply]
  congr 1
  simp

end PartialTrace

section GateLists
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Neighborhoods -/

/-- The sites at distance at most `r` from `Z`. -/
def near (dist : V → V → ℕ) (Z : Finset V) (r : ℝ) : Finset V :=
  univ.filter fun y => ∃ x ∈ Z, (dist x y : ℝ) ≤ r

omit [DecidableEq V] in
theorem mem_near {dist : V → V → ℕ} {Z : Finset V} {r : ℝ} {y : V} :
    y ∈ near dist Z r ↔ ∃ x ∈ Z, (dist x y : ℝ) ≤ r := by simp [near]

omit [DecidableEq V] in
theorem near_mono {dist : V → V → ℕ} {Z Z' : Finset V} {r r' : ℝ} (hZ : Z ⊆ Z') (hr : r ≤ r') :
    near dist Z r ⊆ near dist Z' r' := fun y hy => by
  obtain ⟨x, hx, h⟩ := mem_near.mp hy
  exact mem_near.mpr ⟨x, hZ hx, h.trans hr⟩

omit [DecidableEq V] in
theorem near_near {dist : V → V → ℕ} (tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (Z : Finset V) (r r' : ℝ) : near dist (near dist Z r) r' ⊆ near dist Z (r + r') := fun z hz => by
  obtain ⟨y, hy, h1⟩ := mem_near.mp hz
  obtain ⟨x, hx, h2⟩ := mem_near.mp hy
  refine mem_near.mpr ⟨x, hx, ?_⟩
  have : (dist x z : ℝ) ≤ dist x y + dist y z := by exact_mod_cast tri x y z
  linarith

/-! ### Cones -/

theorem cone_append (l₁ l₂ : List (Gate V q)) (Z : Finset V) :
    cone (l₁ ++ l₂) Z = cone l₂ (cone l₁ Z) := by
  induction l₁ generalizing Z with
  | nil => rfl
  | cons g l ih =>
    rw [List.cons_append, cone, cone]
    split_ifs <;> exact ih _

theorem subset_cone (l : List (Gate V q)) (Z : Finset V) : Z ⊆ cone l Z := by
  induction l generalizing Z with
  | nil => exact subset_refl Z
  | cons g l ih =>
    rw [cone]
    split_ifs
    exacts [ih Z, subset_union_left.trans (ih _)]

/-- One step of a cone: the factors `a` and `b` of a gate `g` cancel if `g` misses the support. -/
theorem supportedOn_step {g : Gate V q} {Z : Finset V} {M a b : Op V q} (hM : SupportedOn Z M)
    (ha : SupportedOn g.supp a) (hb : SupportedOn g.supp b)
    (h : Disjoint g.supp Z → a * b = 1 ∨ g.supp ⊆ Z) : SupportedOn (cone [g] Z) (a * M * b) := by
  rw [cone]
  split_ifs with hd
  · rcases h hd with h1 | h1
    · rw [ha.mul_comm hM hd, Matrix.mul_assoc, h1, Matrix.mul_one]
      exact hM
    · exact ((ha.mono h1).mul hM).mul (hb.mono h1)
  · exact ((ha.mono subset_union_right).mul (hM.mono subset_union_left)).mul
      (hb.mono subset_union_right)

/-! ### Lists of gates with labels -/

section Lists
variable {E : Type*} (gate : E → Gate V q)

/-- The ordered product of the gates in a list. -/
def gp (l : List E) : Op V q := gprod (l.map gate)

/-- The inverse of the ordered product. -/
def gi (l : List E) : Op V q := ginv (l.map gate)

/-- The sum of the sizes `‖g - 1‖ + ‖g⁻¹ - 1‖`. -/
def totalSize (l : List E) : ℝ := (l.map fun e => (gate e).size).sum

theorem gp_nil : gp gate [] = 1 := rfl

theorem gi_nil : gi gate [] = 1 := rfl

theorem gp_cons (e : E) (l : List E) : gp gate (e :: l) = (gate e).op * gp gate l := by
  simp [gp, gprod]

theorem gi_cons (e : E) (l : List E) : gi gate (e :: l) = gi gate l * (gate e).inv := by
  simp [gi, ginv]

theorem totalSize_nil : totalSize gate [] = 0 := rfl

theorem totalSize_cons (e : E) (l : List E) :
    totalSize gate (e :: l) = (gate e).size + totalSize gate l := by simp [totalSize]

theorem gi_mul_gp (l : List E) : gi gate l * gp gate l = 1 := by
  induction l with
  | nil => rw [gi_nil, gp_nil, Matrix.one_mul]
  | cons e l ih =>
    rw [gi_cons, gp_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (gate e).inv, (gate e).inv_op,
      Matrix.one_mul, ih]

theorem size_nonneg (g : Gate V q) : 0 ≤ g.size := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem totalSize_nonneg (l : List E) : 0 ≤ totalSize gate l :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    exact size_nonneg _

theorem totalSize_mono {l l' : List E} (h : l'.Sublist l) : totalSize gate l' ≤ totalSize gate l :=
  (h.map _).sum_le_sum fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    exact size_nonneg _

theorem totalSize_le {l : List E} {c : ℝ} (h : ∀ e ∈ l, (gate e).size ≤ c) :
    totalSize gate l ≤ l.length * c := by
  have := List.sum_le_card_nsmul (l.map fun e => (gate e).size) c fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact h e he
  rwa [List.length_map, nsmul_eq_mul] at this

theorem norm_one_le : ‖(1 : Op V q)‖ ≤ 1 := norm_one_submatrix_le Function.injective_id

theorem norm_op_le (g : Gate V q) : ‖g.op‖ ≤ Real.exp g.size := by
  have h1 := norm_add_le (g.op - 1) 1
  rw [sub_add_cancel] at h1
  have h2 : ‖g.op - 1‖ ≤ g.size := le_add_of_nonneg_right (norm_nonneg _)
  linarith [Real.add_one_le_exp g.size, norm_one_le (V := V) (q := q)]

theorem norm_inv_le (g : Gate V q) : ‖g.inv‖ ≤ Real.exp g.size := by
  have h1 := norm_add_le (g.inv - 1) 1
  rw [sub_add_cancel] at h1
  have h2 : ‖g.inv - 1‖ ≤ g.size := le_add_of_nonneg_left (norm_nonneg _)
  linarith [Real.add_one_le_exp g.size, norm_one_le (V := V) (q := q)]

theorem norm_gp_le (l : List E) : ‖gp gate l‖ ≤ Real.exp (totalSize gate l) := by
  induction l with
  | nil => rw [gp_nil, totalSize_nil, Real.exp_zero]; exact norm_one_le
  | cons e l ih =>
    rw [gp_cons, totalSize_cons, Real.exp_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_op_le _) ih (norm_nonneg _) (Real.exp_pos _).le)

theorem norm_gi_le (l : List E) : ‖gi gate l‖ ≤ Real.exp (totalSize gate l) := by
  induction l with
  | nil => rw [gi_nil, totalSize_nil, Real.exp_zero]; exact norm_one_le
  | cons e l ih =>
    rw [gi_cons, totalSize_cons, Real.exp_add, mul_comm (Real.exp _)]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih (norm_inv_le _) (norm_nonneg _) (Real.exp_pos _).le)

/-- Deleting gates from a product changes it by at most their total size, up to the norm cost. -/
theorem norm_gp_sub_filter_le (p : E → Bool) (l : List E) :
    ‖gp gate l - gp gate (l.filter p)‖ ≤
      Real.exp (totalSize gate l) * totalSize gate (l.filter fun e => !p e) := by
  induction l with
  | nil => simp [gp_nil, totalSize_nil]
  | cons e l ih =>
    have h0 := totalSize_nonneg gate (l.filter fun e => !p e)
    have h1 := norm_gp_le gate l
    have h2 := Real.exp_pos (totalSize gate l)
    have h3 : 1 ≤ Real.exp (gate e).size := Real.one_le_exp (size_nonneg _)
    cases hp : p e with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), gp_cons, gp_cons,
        ← Matrix.mul_sub, totalSize_cons, Real.exp_add, mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_op_le _) ih (norm_nonneg _) (by positivity))
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]), gp_cons,
        totalSize_cons, totalSize_cons, Real.exp_add]
      have e1 : (gate e).op * gp gate l - gp gate (l.filter p) =
          ((gate e).op - 1) * gp gate l + (gp gate l - gp gate (l.filter p)) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
      have h4 : ‖(gate e).op - 1‖ ≤ (gate e).size := le_add_of_nonneg_right (norm_nonneg _)
      have h5 := size_nonneg (gate e)
      rw [e1]
      calc _ ≤ ‖(gate e).op - 1‖ * ‖gp gate l‖ + ‖gp gate l - gp gate (l.filter p)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ (gate e).size * Real.exp (totalSize gate l) +
            Real.exp (totalSize gate l) * totalSize gate (l.filter fun e => !p e) := by gcongr
        _ = 1 * Real.exp (totalSize gate l) *
            ((gate e).size + totalSize gate (l.filter fun e => !p e)) := by ring
        _ ≤ _ := by gcongr

theorem norm_gi_sub_filter_le (p : E → Bool) (l : List E) :
    ‖gi gate l - gi gate (l.filter p)‖ ≤
      Real.exp (totalSize gate l) * totalSize gate (l.filter fun e => !p e) := by
  induction l with
  | nil => simp [gi_nil, totalSize_nil]
  | cons e l ih =>
    have h0 := totalSize_nonneg gate (l.filter fun e => !p e)
    have h1 := norm_gi_le gate l
    have h2 := Real.exp_pos (totalSize gate l)
    have h3 : 1 ≤ Real.exp (gate e).size := Real.one_le_exp (size_nonneg _)
    cases hp : p e with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), gi_cons, gi_cons,
        ← Matrix.sub_mul, totalSize_cons, Real.exp_add]
      refine (norm_mul_le _ _).trans ((mul_le_mul ih (norm_inv_le (gate e))
        (norm_nonneg (gate e).inv) (by positivity)).trans_eq (by ring))
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]), gi_cons,
        totalSize_cons, totalSize_cons, Real.exp_add]
      have e1 : gi gate l * (gate e).inv - gi gate (l.filter p) =
          gi gate l * ((gate e).inv - 1) + (gi gate l - gi gate (l.filter p)) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; abel
      have h4 : ‖(gate e).inv - 1‖ ≤ (gate e).size := le_add_of_nonneg_left (norm_nonneg _)
      have h5 := size_nonneg (gate e)
      rw [e1]
      calc _ ≤ ‖gi gate l‖ * ‖(gate e).inv - 1‖ + ‖gi gate l - gi gate (l.filter p)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ Real.exp (totalSize gate l) * (gate e).size +
            Real.exp (totalSize gate l) * totalSize gate (l.filter fun e => !p e) := by gcongr
        _ = 1 * Real.exp (totalSize gate l) *
            ((gate e).size + totalSize gate (l.filter fun e => !p e)) := by ring
        _ ≤ _ := by gcongr

/-! ### Ratios of Gram matrices -/

/-- `F' F⁻¹` for `F = G† G` and `F' = G'† G'`, where `G'` keeps only the gates with `keep`. -/
def ratio (keep : E → Bool) (l : List E) : Op V q :=
  (gp gate (l.filter keep))ᴴ * (gp gate (l.filter keep) * gi gate l) * (gi gate l)ᴴ

theorem ratio_nil (keep : E → Bool) : ratio gate keep [] = 1 := by
  simp [ratio, gp_nil, gi_nil]

theorem ratio_eq (keep : E → Bool) (l : List E) : ratio gate keep l =
    (gp gate (l.filter keep))ᴴ * gp gate (l.filter keep) * (gi gate l * (gi gate l)ᴴ) := by
  simp only [ratio, Matrix.mul_assoc]

theorem gram_inv (l : List E) :
    gi gate l * (gi gate l)ᴴ * ((gp gate l)ᴴ * gp gate l) = 1 := by
  have h : (gi gate l)ᴴ * (gp gate l)ᴴ = 1 := by
    rw [← conjTranspose_mul, mul_eq_one_comm.mp (gi_mul_gp gate l), conjTranspose_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gi gate l)ᴴ, h, Matrix.one_mul, gi_mul_gp]

variable {gate}

/-- Every deleted gate meets `Z` or is contained in `Z`. -/
def Sourced (gate : E → Gate V q) (keep : E → Bool) (l : List E) (Z : Finset V) : Prop :=
  ∀ e ∈ l, keep e = false → ¬ Disjoint (gate e).supp Z ∨ (gate e).supp ⊆ Z

theorem Sourced.mono {keep : E → Bool} {l : List E} {Z Z' : Finset V}
    (h : Sourced gate keep l Z) (hZ : Z ⊆ Z') : Sourced gate keep l Z' := fun e he hk =>
  (h e he hk).imp (fun h1 h2 => h1 (h2.mono_right hZ)) fun h1 => h1.trans hZ

/-- In `G' G⁻¹` the gates outside the backward cone of the deleted gates cancel. -/
theorem supportedOn_inner {keep : E → Bool} {Z : Finset V} (l : List E)
    (h : Sourced gate keep l Z) :
    SupportedOn (cone (l.map gate).reverse Z) (gp gate (l.filter keep) * gi gate l) := by
  induction l with
  | nil =>
    rw [List.filter_nil, gp_nil, gi_nil, Matrix.one_mul]
    exact SupportedOn.one _
  | cons e l ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem e he')
    rw [List.map_cons, List.reverse_cons, cone_append, gi_cons]
    cases hk : keep e with
    | true =>
      rw [List.filter_cons_of_pos hk, gp_cons, show (gate e).op * gp gate (l.filter keep) *
        (gi gate l * (gate e).inv) = (gate e).op * (gp gate (l.filter keep) * gi gate l) *
          (gate e).inv by simp only [Matrix.mul_assoc]]
      exact supportedOn_step ih' (gate e).supp_op (gate e).supp_inv fun _ => .inl (gate e).op_inv
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk]), ← Matrix.mul_assoc,
        ← Matrix.one_mul (gp gate (l.filter keep) * gi gate l)]
      refine supportedOn_step ih' (SupportedOn.one _) (gate e).supp_inv fun hd => .inr ?_
      rcases h e List.mem_cons_self hk with h1 | h1
      · exact absurd (hd.mono_right (subset_cone _ Z)) h1
      · exact h1.trans (subset_cone _ Z)

theorem supportedOn_outer {keep : E → Bool} (l : List E) {Z : Finset V} {M : Op V q}
    (hM : SupportedOn Z M) (h : Sourced gate keep l Z) :
    SupportedOn (cone (l.map gate) Z) ((gp gate (l.filter keep))ᴴ * M * (gi gate l)ᴴ) := by
  induction l generalizing Z M with
  | nil =>
    rw [List.filter_nil, gp_nil, gi_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact hM
  | cons e l ih =>
    have h0 : Sourced gate keep l Z := fun e' he' => h e' (List.mem_cons_of_mem e he')
    have h1 : cone ((e :: l).map gate) Z = cone (l.map gate) (cone [gate e] Z) := by
      rw [← cone_append]; rfl
    have h2 : (gate e).opᴴ * (gate e).invᴴ = 1 := by
      rw [← conjTranspose_mul, (gate e).inv_op, conjTranspose_one]
    rw [h1, gi_cons]
    cases hk : keep e with
    | true =>
      rw [List.filter_cons_of_pos hk, gp_cons, show ((gate e).op * gp gate (l.filter keep))ᴴ * M *
        (gi gate l * (gate e).inv)ᴴ = (gp gate (l.filter keep))ᴴ *
          ((gate e).opᴴ * M * (gate e).invᴴ) * (gi gate l)ᴴ by
            simp only [conjTranspose_mul, Matrix.mul_assoc]]
      exact ih (supportedOn_step hM (gate e).supp_op.conjTranspose (gate e).supp_inv.conjTranspose
        fun _ => .inl h2) (h0.mono (subset_cone _ Z))
    | false =>
      rw [List.filter_cons_of_neg (by simp [hk]), show (gp gate (l.filter keep))ᴴ * M *
        (gi gate l * (gate e).inv)ᴴ = (gp gate (l.filter keep))ᴴ *
          (1 * M * (gate e).invᴴ) * (gi gate l)ᴴ by
            simp only [conjTranspose_mul, Matrix.mul_assoc, Matrix.one_mul]]
      exact ih (supportedOn_step hM (SupportedOn.one _) (gate e).supp_inv.conjTranspose
        fun hd => .inr ((h e List.mem_cons_self hk).resolve_left (not_not.mpr hd)))
        (h0.mono (subset_cone _ Z))

/-- The ratio `F' F⁻¹` is supported in the forward cone of the backward cone of the source. -/
theorem supportedOn_ratio {keep : E → Bool} {Z : Finset V} (l : List E)
    (h : Sourced gate keep l Z) :
    SupportedOn (cone (l.map gate) (cone (l.map gate).reverse Z)) (ratio gate keep l) :=
  supportedOn_outer l (supportedOn_inner l h) (h.mono (subset_cone _ Z))

/-- The Gram matrix of the gates that miss `x` acts trivially at `x`. -/
theorem supportedOn_gram_miss (x : V) (l : List E) : SupportedOn {x}ᶜ
    ((gp gate (l.filter fun e => decide (x ∉ (gate e).supp)))ᴴ *
      gp gate (l.filter fun e => decide (x ∉ (gate e).supp))) := by
  have h : SupportedOn {x}ᶜ (gp gate (l.filter fun e => decide (x ∉ (gate e).supp))) := by
    refine SupportedOn.list_prod fun A hA => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    have hx : x ∉ (gate e).supp := by simpa using (List.mem_filter.mp he).2
    exact (gate e).supp_op.mono fun y hy => by
      rw [mem_compl, mem_singleton]
      rintro rfl
      exact hx hy
  exact h.conjTranspose.mul h

variable (gate)

/-- Four factors, each changed by at most `ε`. -/
theorem norm_four_sub_le {n : Type*} [Fintype n] [DecidableEq n] {a b c d a' b' c' d' : Matrix n n ℂ}
    {M ε : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (ha' : ‖a'‖ ≤ M) (hb' : ‖b'‖ ≤ M)
    (hc' : ‖c'‖ ≤ M) (hd : ‖d‖ ≤ M) (h1 : ‖a - a'‖ ≤ ε) (h2 : ‖b - b'‖ ≤ ε)
    (h3 : ‖c - c'‖ ≤ ε) (h4 : ‖d - d'‖ ≤ ε) :
    ‖a * (b * c) * d - a' * (b' * c') * d'‖ ≤ 4 * M ^ 3 * ε := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  have e : a * (b * c) * d - a' * (b' * c') * d' = (a - a') * (b * c) * d +
      a' * ((b - b') * c) * d + a' * (b' * (c - c')) * d + a' * (b' * c') * (d - d') := by
    noncomm_ring
  have t : ∀ {w x y z : Matrix n n ℂ} {W X Y Z : ℝ}, ‖w‖ ≤ W → ‖x‖ ≤ X → ‖y‖ ≤ Y → ‖z‖ ≤ Z →
      ‖w * (x * y) * z‖ ≤ W * (X * Y) * Z := fun {w x y z W X Y Z} hw hx hy hz => by
    have hW := (norm_nonneg _).trans hw
    have hX := (norm_nonneg _).trans hx
    have hY := (norm_nonneg _).trans hy
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hw
      ((norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hX)) (norm_nonneg _) hW)) hz
      (norm_nonneg _) (by positivity))
  rw [e]
  have := norm_add_le ((a - a') * (b * c) * d + a' * ((b - b') * c) * d + a' * (b' * (c - c')) * d)
    (a' * (b' * c') * (d - d'))
  have := norm_add_le ((a - a') * (b * c) * d + a' * ((b - b') * c) * d) (a' * (b' * (c - c')) * d)
  have := norm_add_le ((a - a') * (b * c) * d) (a' * ((b - b') * c) * d)
  have := t h1 hb hc hd
  have := t ha' h2 hc hd
  have := t ha' hb' h3 hd
  have := t ha' hb' hc' h4
  nlinarith

theorem norm_gram_sub_le {n : Type*} [Fintype n] [DecidableEq n] {b c b' c' : Matrix n n ℂ}
    {M ε : ℝ} (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (hb' : ‖b'‖ ≤ M) (hc' : ‖c'‖ ≤ M)
    (h1 : ‖b - b'‖ ≤ ε) (h2 : ‖c - c'‖ ≤ ε) :
    ‖bᴴ * (b * c) * cᴴ - b'ᴴ * (b' * c') * c'ᴴ‖ ≤ 4 * M ^ 3 * ε := by
  have e : ∀ A : Matrix n n ℂ, ‖Aᴴ‖ = ‖A‖ := l2_opNorm_conjTranspose
  refine norm_four_sub_le ((e b).trans_le hb) hb hc ((e b').trans_le hb') hb' hc'
    ((e c).trans_le hc) ?_ h1 h2 ?_
  · rw [← conjTranspose_sub, e]; exact h1
  · rw [← conjTranspose_sub, e]; exact h2

/-- Deleting the gates outside `p` from both products changes the ratio by their total size. -/
theorem norm_ratio_sub_le (keep p : E → Bool) (l : List E) {T : ℝ} (hT : totalSize gate l ≤ T) :
    ‖ratio gate keep (l.filter p) - ratio gate keep l‖ ≤
      4 * Real.exp (4 * T) * totalSize gate (l.filter fun e => !p e) := by
  set δ := totalSize gate (l.filter fun e => !p e) with hδ
  have h0 : 0 ≤ δ := totalSize_nonneg _ _
  have hs : ∀ l' : List E, l'.Sublist l → Real.exp (totalSize gate l') ≤ Real.exp T := fun l' h =>
    Real.exp_le_exp.mpr ((totalSize_mono gate h).trans hT)
  have e1 : (l.filter p).filter keep = (l.filter keep).filter p := List.filter_comm _ _ _
  have s1 : (l.filter keep).Sublist l := List.filter_sublist
  have s2 : (l.filter p).Sublist l := List.filter_sublist
  have s3 : ((l.filter keep).filter p).Sublist l := List.filter_sublist.trans s1
  have a1 : ‖gp gate (l.filter keep) - gp gate ((l.filter keep).filter p)‖ ≤ Real.exp T * δ := by
    refine (norm_gp_sub_filter_le gate p _).trans (mul_le_mul (hs _ s1) (totalSize_mono gate ?_)
      (totalSize_nonneg _ _) (Real.exp_pos _).le)
    rw [List.filter_comm]
    exact List.filter_sublist
  have a2 : ‖gi gate l - gi gate (l.filter p)‖ ≤ Real.exp T * δ :=
    (norm_gi_sub_filter_le gate p l).trans (mul_le_mul_of_nonneg_right (hs l (List.Sublist.refl l)) h0)
  have b1 := (norm_gp_le gate (l.filter keep)).trans (hs _ s1)
  have b2 := (norm_gp_le gate ((l.filter keep).filter p)).trans (hs _ s3)
  have b3 := (norm_gi_le gate l).trans (hs _ (List.Sublist.refl l))
  have b4 := (norm_gi_le gate (l.filter p)).trans (hs _ s2)
  have h := norm_gram_sub_le b1 b3 b2 b4 a1 a2
  rw [norm_sub_rev, ratio, ratio, e1]
  refine h.trans_eq ?_
  rw [show (4 : ℝ) * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

end Lists

end GateLists

section Process
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Rewriting inside the partial trace -/

/-- Inside `Tr_I (ξ_I · F)` the operator `A` can be replaced by finitely many terms supported on sets
of at most `M` sites of `I`. The absolute weights, multiplied by `exp (h |S|)`, sum to at most `B`,
and the error is at most `E`. The sets and the bounds do not depend on the density `ξ`. -/
def Rewrites (I : Finset V) (F : Op V q) (M : ℕ) (h : ℝ)
    (A : (V → Matrix (Fin q) (Fin q) ℂ) → Op V q) (B E : ℝ) : Prop :=
  ∃ (𝒜 : Type) (_ : Fintype 𝒜) (S : 𝒜 → Finset V) (b : 𝒜 → ℝ)
    (W : 𝒜 → (V → Matrix (Fin q) (Fin q) ℂ) → Op V q),
    (∀ α, S α ⊆ I ∧ #(S α) ≤ M ∧ 0 ≤ b α) ∧
    ∑ α, Real.exp (h * #(S α)) * b α ≤ B ∧
    ∀ ξ, IsDens I ξ → (∀ α, SupportedOn (S α) (W α ξ) ∧ ‖W α ξ‖ ≤ b α) ∧
      ‖inputTrace I F ξ (A ξ) - ∑ α, inputTrace I F ξ (W α ξ)‖ ≤ E

section Rewrites
variable {I : Finset V} {F : Op V q} {M : ℕ} {h : ℝ}
  {A A₁ A₂ : (V → Matrix (Fin q) (Fin q) ℂ) → Op V q} {B B₁ B₂ E E₁ E₂ : ℝ}

theorem Rewrites.mono (hA : Rewrites I F M h A B₁ E₁) (hB : B₁ ≤ B₂) (hE : E₁ ≤ E₂) :
    Rewrites I F M h A B₂ E₂ := by
  obtain ⟨𝒜, _, S, b, W, h1, h2, h3⟩ := hA
  exact ⟨𝒜, inferInstance, S, b, W, h1, h2.trans hB, fun ξ hξ => ⟨(h3 ξ hξ).1, (h3 ξ hξ).2.trans hE⟩⟩

theorem Rewrites.add (h₁ : Rewrites I F M h A₁ B₁ E₁) (h₂ : Rewrites I F M h A₂ B₂ E₂)
    (hA : ∀ ξ, IsDens I ξ → inputTrace I F ξ (A ξ) = inputTrace I F ξ (A₁ ξ) + inputTrace I F ξ (A₂ ξ)) :
    Rewrites I F M h A (B₁ + B₂) (E₁ + E₂) := by
  obtain ⟨𝒜, _, S, b, W, h1, h2, h3⟩ := h₁
  obtain ⟨𝒜', _, S', b', W', h1', h2', h3'⟩ := h₂
  refine ⟨𝒜 ⊕ 𝒜', inferInstance, Sum.elim S S', Sum.elim b b', Sum.elim W W', ?_, ?_, ?_⟩
  · rintro (α | α)
    exacts [h1 α, h1' α]
  · rw [Fintype.sum_sum_type]
    exact add_le_add h2 h2'
  · intro ξ hξ
    refine ⟨?_, ?_⟩
    · rintro (α | α)
      exacts [(h3 ξ hξ).1 α, (h3' ξ hξ).1 α]
    · rw [Fintype.sum_sum_type, hA ξ hξ, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (h3 ξ hξ).2 (h3' ξ hξ).2)

/-- A small operator can be dropped. -/
theorem Rewrites.drop {b : ℝ} (hF : ‖F‖ ≤ 2) (hA : ∀ ξ, IsDens I ξ → ‖A ξ‖ ≤ b) :
    Rewrites I F M h A 0 (2 * b) := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun α => α.elim, by simp,
    fun ξ hξ => ⟨fun α => α.elim, ?_⟩⟩
  rw [Fintype.sum_empty, sub_zero]
  refine (norm_inputTrace_le hξ _).trans ?_
  have h1 := hA ξ hξ
  have h2 := (norm_nonneg _).trans h1
  rw [mul_comm 2 b]
  exact mul_le_mul h1 hF (norm_nonneg _) h2

/-- An operator on a small set can be kept. -/
theorem Rewrites.keep {b : ℝ} {S : Finset V} (hS : S ⊆ I) (hM : #S ≤ M) (hb : 0 ≤ b)
    (hA : ∀ ξ, IsDens I ξ → SupportedOn S (A ξ) ∧ ‖A ξ‖ ≤ b) :
    Rewrites I F M h A (Real.exp (h * #S) * b) 0 := by
  refine ⟨Unit, inferInstance, fun _ => S, fun _ => b, fun _ => A, fun _ => ⟨hS, hM, hb⟩, by simp,
    fun ξ hξ => ⟨fun _ => hA ξ hξ, by simp⟩⟩

theorem Rewrites.sum {ι : Type*} {s : Finset ι}
    {A' : ι → (V → Matrix (Fin q) (Fin q) ℂ) → Op V q} {β ε : ι → ℝ}
    (hs : ∀ i ∈ s, Rewrites I F M h (A' i) (β i) (ε i))
    (hA : ∀ ξ, IsDens I ξ → inputTrace I F ξ (A ξ) = ∑ i ∈ s, inputTrace I F ξ (A' i ξ)) :
    Rewrites I F M h A (∑ i ∈ s, β i) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun α => α.elim, by simp,
      fun ξ hξ => ⟨fun α => α.elim, by simp [hA ξ hξ]⟩⟩
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine (hs i (mem_insert_self i s)).add (A₂ := fun ξ => ∑ j ∈ s, A' j ξ)
      (ih (fun j hj => hs j (mem_insert_of_mem hj)) fun ξ _ => map_sum _ _ _) fun ξ hξ => ?_
    rw [hA ξ hξ, sum_insert hi, map_sum]

/-- **The rewriting process.** The state consists of the support `S`, the cost `w` spent so far, and
the current level `r`. All sites of `S` at depth `d x < r` are removed with Eq. (431). When none is
left, the term is kept if `|S| ≤ M`, and otherwise the level increases by one. A term is dropped once
its cost reaches the budget `B`. The abstract invariant `Inv` guarantees that the sites stay in `I`. -/
theorem rewrites_of_invariant (hF : ‖F‖ ≤ 2) {Fi : Op V q} (hFi : Fi * F = 1) {n : ℕ}
    {K : V → ℕ → Op V q} {ball : V → ℕ → Finset V} {k cost : ℕ → ℝ}
    (hK : ∀ x ∈ I, ∃ G, SupportedOn {x}ᶜ G ∧ ∑ i ∈ range n, K x i = 1 - G * Fi)
    (hKs : ∀ x ∈ I, ∀ i ∈ range n, SupportedOn (ball x i) (K x i) ∧ ‖K x i‖ ≤ k i)
    (hcost : ∀ i ∈ range n, 1 ≤ cost i) {d : V → ℕ} {Inv : Finset V → ℝ → ℕ → Prop}
    {l B κ : ℝ} {X : ℕ} (hl : 0 ≤ l) (hκ0 : 0 ≤ κ)
    (hκ : ∑ i ∈ range n, 2 * k i * Real.exp (l * cost i) ≤ κ)
    (h1 : ∀ S w r, Inv S w r → S ⊆ I ∧ 2 * #S * κ ≤ 1 ∧ r < X)
    (h2 : ∀ S w r x, Inv S w r → x ∈ S → d x < r → Inv (S.erase x) w r)
    (h3 : ∀ S w r x, ∀ i ∈ range n, Inv S w r → x ∈ S → d x < r → w + cost i < B →
      Inv (S ∪ ball x i) (w + cost i) r)
    (h4 : ∀ S w r, Inv S w r → (∀ x ∈ S, r ≤ d x) → M < #S → Inv S w (r + 1))
    (h5 : ∀ S w r, Inv S w r → (∀ x ∈ S, r ≤ d x) → #S ≤ M → h * #S ≤ l * w) :
    ∀ (m : ℕ) (w : ℝ) (S : Finset V) (r : ℕ) (A : (V → Matrix (Fin q) (Fin q) ℂ) → Op V q) (b : ℝ),
      B ≤ w + m → (w < B → Inv S w r) → 0 ≤ b →
      (∀ ξ, IsDens I ξ → SupportedOn S (A ξ) ∧ ‖A ξ‖ ≤ b) →
      Rewrites I F M h A (2 * b * Real.exp (l * w)) (4 * b * Real.exp (l * (w - B))) := by
  -- a term with cost at least `B` is dropped
  have hdrop : ∀ (w : ℝ) (A : (V → Matrix (Fin q) (Fin q) ℂ) → Op V q) (b : ℝ), B ≤ w → 0 ≤ b →
      (∀ ξ, IsDens I ξ → ‖A ξ‖ ≤ b) →
      Rewrites I F M h A (2 * b * Real.exp (l * w)) (4 * b * Real.exp (l * (w - B))) :=
    fun w A b hw hb hA => (Rewrites.drop hF hA).mono (by positivity) (by
      have : 1 ≤ Real.exp (l * (w - B)) := Real.one_le_exp (mul_nonneg hl (by linarith))
      nlinarith)
  intro m
  induction m with
  | zero =>
    intro w S r A b hw _ hb hA
    exact hdrop w A b (by simpa using hw) hb fun ξ hξ => (hA ξ hξ).2
  | succ m ih =>
    intro w S r A b hw hInv hb hA
    by_cases hwB : B ≤ w
    · exact hdrop w A b hwB hb fun ξ hξ => (hA ξ hξ).2
    rw [not_le] at hwB
    set e := Real.exp (l * w) with he
    set e' := Real.exp (l * (w - B)) with he'
    have he0 : 0 < e := Real.exp_pos _
    have he0' : 0 < e' := Real.exp_pos _
    -- for a fixed cost, induct on the number of levels and sites that are left
    have inner : ∀ (j : ℕ) (S : Finset V) (r : ℕ) (A : (V → Matrix (Fin q) (Fin q) ℂ) → Op V q),
        (X - r) + #S = j → Inv S w r →
        (∀ ξ, IsDens I ξ → SupportedOn S (A ξ) ∧ ‖A ξ‖ ≤ b) →
        Rewrites I F M h A ((1 + 2 * #S * κ) * b * e) (2 * (1 + 2 * #S * κ) * b * e') := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro S r A hj hI hA
        obtain ⟨hSI, hSκ, hr⟩ := h1 S w r hI
        by_cases hx : ∃ x ∈ S, d x < r
        · obtain ⟨x, hxS, hxr⟩ := hx
          have hxI := hSI hxS
          have hcard := card_erase_add_one hxS
          have r1 := ihj _ (by omega) (S.erase x) r (fun ξ => siteAvg ξ x (A ξ)) rfl
            (h2 S w r x hI hxS hxr) fun ξ hξ => ⟨supportedOn_siteAvg hxS (hA ξ hξ).1,
              (norm_siteAvg_le (hξ.mono (singleton_subset_iff.mpr hxI)) _).trans (hA ξ hξ).2⟩
          have r2 : ∀ i ∈ range n, Rewrites I F M h
              (fun ξ => (A ξ - siteAvg ξ x (A ξ)) * K x i)
              (2 * (2 * b * k i) * Real.exp (l * (w + cost i)))
              (4 * (2 * b * k i) * Real.exp (l * (w + cost i - B))) := fun i hi => by
            have hk := (norm_nonneg _).trans (hKs x hxI i hi).2
            refine ih (w + cost i) (S ∪ ball x i) r _ (2 * b * k i) ?_
              (fun hlt => h3 S w r x i hi hI hxS hxr hlt) (by positivity) fun ξ hξ => ⟨?_, ?_⟩
            · have := hcost i hi
              push_cast at hw
              linarith
            · exact (((hA ξ hξ).1.sub ((supportedOn_siteAvg hxS (hA ξ hξ).1).mono
                (erase_subset x S))).mono subset_union_left).mul
                ((hKs x hxI i hi).1.mono subset_union_right)
            · have h6 := norm_sub_le (A ξ) (siteAvg ξ x (A ξ))
              have h7 := norm_siteAvg_le (hξ.mono (singleton_subset_iff.mpr hxI)) (A ξ)
              have h8 := (hA ξ hξ).2
              exact (norm_mul_le _ _).trans (mul_le_mul (by linarith) (hKs x hxI i hi).2
                (norm_nonneg _) (by linarith))
          have r3 := Rewrites.sum (A := fun ξ => ∑ i ∈ range n, (A ξ - siteAvg ξ x (A ξ)) * K x i) r2
            fun ξ _ => map_sum _ _ _
          obtain ⟨G, hG, hKG⟩ := hK x hxI
          refine (r1.add r3 fun ξ hξ => ?_).mono ?_ ?_
          · rw [map_sum]
            exact inputTrace_step hxI hξ hFi hG hKG (A ξ)
          · have e1 : ∑ i ∈ range n, 2 * (2 * b * k i) * Real.exp (l * (w + cost i)) =
                2 * b * e * ∑ i ∈ range n, 2 * k i * Real.exp (l * cost i) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_add, Real.exp_add, he]
              ring
            have e2 : 2 * b * e * ∑ i ∈ range n, 2 * k i * Real.exp (l * cost i) ≤ 2 * b * e * κ :=
              mul_le_mul_of_nonneg_left hκ (by positivity)
            rw [e1, ← hcard]
            push_cast
            linarith
          · have e1 : ∑ i ∈ range n, 4 * (2 * b * k i) * Real.exp (l * (w + cost i - B)) =
                4 * b * e' * ∑ i ∈ range n, 2 * k i * Real.exp (l * cost i) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [show l * (w + cost i - B) = l * (w - B) + l * cost i by ring, Real.exp_add, he']
              ring
            have e2 : 4 * b * e' * ∑ i ∈ range n, 2 * k i * Real.exp (l * cost i) ≤ 4 * b * e' * κ :=
              mul_le_mul_of_nonneg_left hκ (by positivity)
            rw [e1, ← hcard]
            push_cast
            linarith
        · have hx' : ∀ x ∈ S, r ≤ d x := fun x hxS => not_lt.mp fun hlt => hx ⟨x, hxS, hlt⟩
          by_cases hM : #S ≤ M
          · refine (Rewrites.keep hSI hM hb hA).mono ?_ (by positivity)
            have h7 : Real.exp (h * #S) ≤ e := Real.exp_le_exp.mpr (h5 S w r hI hx' hM)
            have h8 : 0 ≤ 2 * (#S : ℝ) * κ := by positivity
            nlinarith [mul_nonneg hb he0.le]
          · exact ihj _ (by omega) S (r + 1) A rfl (h4 S w r hI hx' (not_le.mp hM)) hA
    have hI := hInv hwB
    have h6 := (h1 S w r hI).2.1
    refine (inner _ S r A rfl hI hA).mono ?_ ?_
    · have : (1 + 2 * #S * κ) * b * e ≤ 2 * b * e := by gcongr; linarith
      exact this
    · have : 2 * (1 + 2 * #S * κ) * b * e' ≤ 2 * 2 * b * e' := by gcongr; linarith
      linarith

end Rewrites

end Process

section Counting
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### The occupied radii -/

/-- The number of sites of `S` at depth at least `t`, cut off at `cap` and summed over the radii
`r ≤ t < X`. It measures how many radii the support can still block. -/
def load (d : V → ℕ) (cap X : ℕ) (S : Finset V) (r : ℕ) : ℕ :=
  ∑ t ∈ Ico r X, min #{y ∈ S | t ≤ d y} cap

section Load
variable {d : V → ℕ} {cap X r : ℕ} {S S' : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem load_mono (h : S ⊆ S') : load d cap X S r ≤ load d cap X S' r :=
  sum_le_sum fun _ _ => min_le_min_right _ (card_le_card (filter_subset_filter _ h))

omit [Fintype V] in
theorem load_union_le (S S' : Finset V) :
    load d cap X (S ∪ S') r ≤ load d cap X S r + load d cap X S' r := by
  rw [load, load, load, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := card_union_le {y ∈ S | t ≤ d y} {y ∈ S' | t ≤ d y}
  rw [← filter_union] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- A set of at most `m` sites at depths at most `a + k`, with `a < r`, blocks at most `k` radii. -/
theorem load_le {a k m : ℕ} (ha : a < r) (hd : ∀ y ∈ S, d y ≤ a + k) (hm : #S ≤ m) :
    load d cap X S r ≤ k * min m cap := by
  have h1 : load d cap X S r ≤ ∑ t ∈ Ico (a + 1) (a + k + 1), min m cap := by
    refine (sum_le_sum_of_ne_zero (s := Ico r X) (t := Ico (a + 1) (a + k + 1)) fun t ht h0 => ?_).trans
      (sum_le_sum fun t _ => min_le_min_right _ ((card_filter_le _ _).trans hm))
    have h2 : #{y ∈ S | t ≤ d y} ≠ 0 := fun h => h0 (by rw [h, Nat.zero_min])
    obtain ⟨y, hy⟩ := card_ne_zero.mp h2
    have h3 := hd y (mem_filter.mp hy).1
    have h4 := (mem_filter.mp hy).2
    have h5 := (mem_Ico.mp ht).1
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rwa [sum_const, Nat.card_Ico, smul_eq_mul, show a + k + 1 - (a + 1) = k by omega] at h1

omit [Fintype V] [DecidableEq V] in
/-- If all of at least `cap` sites are at depth at least `r`, then the radius `r` is blocked. -/
theorem load_succ (hr : r < X) (hd : ∀ y ∈ S, r ≤ d y) (hc : cap ≤ #S) :
    load d cap X S r = cap + load d cap X S (r + 1) := by
  rw [load, sum_eq_sum_Ico_succ_bot hr, filter_true_of_mem hd, min_eq_right hc]
  rfl

end Load

/-! ### Depth below the tile -/

omit [DecidableEq V] in
/-- The distance from the tile `D`. If `D` is empty, every site is out of reach. -/
theorem exists_depth {dist : V → V → ℕ} (tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (D : Finset V) (X : ℕ) : ∃ d : V → ℕ, (∀ x y, d y ≤ d x + dist x y) ∧
      (∀ (r : ℝ), ∀ y ∈ near dist D r, (d y : ℝ) ≤ r) ∧ ∀ y, d y ≤ X → y ∈ near dist D X := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · refine ⟨fun _ => X + 1, fun x y => Nat.le_add_right _ _, fun r y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, -⟩ := mem_near.mp hy
      exact absurd hx (notMem_empty x)
    · exact absurd (show X + 1 ≤ X from hy) (by omega)
  · refine ⟨fun y => D.inf' hD fun z => dist z y, fun x y => ?_, fun r y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨z, hz, h⟩ := D.exists_mem_eq_inf' hD fun z => dist z x
      change D.inf' hD (fun z => dist z y) ≤ D.inf' hD (fun z => dist z x) + dist x y
      rw [h]
      exact (inf'_le _ hz).trans (tri z x y)
    · obtain ⟨x, hx, h⟩ := mem_near.mp hy
      exact le_trans (by exact_mod_cast inf'_le (fun z => dist z y) hx) h
    · obtain ⟨z, hz, h⟩ := D.exists_mem_eq_inf' hD fun z => dist z y
      change D.inf' hD (fun z => dist z y) ≤ X at hy
      rw [h] at hy
      exact mem_near.mpr ⟨z, hz, by exact_mod_cast hy⟩

theorem card_near_le {dist : V → V → ℕ} {C : ℝ}
    (grow : ∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) (D : Finset V) (r : ℕ) :
    (#(near dist D r) : ℝ) ≤ #D * (C * (1 + r) ^ 2) := by
  have h : near dist D r ⊆ D.biUnion fun x => {y | dist x y ≤ r} := fun y hy => by
    obtain ⟨x, hx, h⟩ := mem_near.mp hy
    exact mem_biUnion.mpr ⟨x, hx, by simpa using h⟩
  calc (#(near dist D r) : ℝ) ≤ ∑ x ∈ D, (#{y | dist x y ≤ r} : ℝ) := by
        exact_mod_cast (card_le_card h).trans card_biUnion_le
    _ ≤ ∑ _x ∈ D, C * (1 + (r : ℝ)) ^ 2 := sum_le_sum fun x _ => grow x r
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-! ### The invariant of the process -/

/-- The invariant. All sites are at depth at most `X`, the depth is bounded by the cost, and the cost
pays for all the radii `r₀, …, r - 1` where the process did not stop, and for those that the present
support can still block. -/
structure Inv (d : V → ℕ) (cap X r₀ : ℕ) (c₁ ρ B : ℝ) (S : Finset V) (w : ℝ) (r : ℕ) : Prop where
  nonneg : 0 ≤ w
  lt : w < B
  level : r₀ ≤ r
  depth : ∀ y ∈ S, d y ≤ X
  reach : ∀ y ∈ S, (d y : ℝ) ≤ ρ * w
  paid : (load d cap X S r : ℝ) + cap * (r - r₀) ≤ c₁ * cap * w

section Inv
variable {d : V → ℕ} {cap X r₀ : ℕ} {c₁ ρ B : ℝ} {S : Finset V} {w : ℝ} {r : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The level of a term within the budget is bounded. -/
theorem Inv.level_le (h : Inv d cap X r₀ c₁ ρ B S w r) (hcap : 0 < cap) (hc : 0 ≤ c₁) :
    (r : ℝ) ≤ r₀ + c₁ * B := by
  have h1 := h.paid
  have h2 : (0 : ℝ) ≤ load d cap X S r := Nat.cast_nonneg _
  have h3 : (0 : ℝ) < cap := by exact_mod_cast hcap
  have h4 : (cap : ℝ) * (r - r₀) ≤ cap * (c₁ * w) := by linarith
  have h5 := le_of_mul_le_mul_left h4 h3
  have h6 := mul_le_mul_of_nonneg_left h.lt.le hc
  linarith

omit [Fintype V] in
theorem Inv.erase (h : Inv d cap X r₀ c₁ ρ B S w r) (x : V) :
    Inv d cap X r₀ c₁ ρ B (S.erase x) w r where
  nonneg := h.nonneg
  lt := h.lt
  level := h.level
  depth y hy := h.depth y (mem_of_mem_erase hy)
  reach y hy := h.reach y (mem_of_mem_erase hy)
  paid := by
    have h1 : (load d cap X (S.erase x) r : ℝ) ≤ load d cap X S r := by
      exact_mod_cast load_mono (erase_subset x S)
    linarith [h.paid]

omit [Fintype V] in
/-- One use of the second alternative in Eq. (431), at a site `x` below the level `r`. -/
theorem Inv.union (h : Inv d cap X r₀ c₁ ρ B S w r) (hcap : 0 < cap) (hc : 0 ≤ c₁) {x : V}
    (hx : x ∈ S) (hxr : d x < r) {U : Finset V} {k m : ℕ} {v : ℝ} (hU : ∀ y ∈ U, d y ≤ d x + k)
    (hm : #U ≤ m) (hv : 0 ≤ v) (hk : (k : ℝ) ≤ ρ * v) (hkm : (k * min m cap : ℝ) ≤ c₁ * cap * v)
    (hX : r₀ + c₁ * B + k ≤ X) (hB : w + v < B) :
    Inv d cap X r₀ c₁ ρ B (S ∪ U) (w + v) r where
  nonneg := add_nonneg h.nonneg hv
  lt := hB
  level := h.level
  depth y hy := by
    rcases mem_union.mp hy with hy | hy
    · exact h.depth y hy
    · have h1 : (d y : ℝ) ≤ d x + k := by exact_mod_cast hU y hy
      have h2 : (d x : ℝ) ≤ r := by exact_mod_cast hxr.le
      have h3 := h.level_le hcap hc
      exact_mod_cast (by linarith : (d y : ℝ) ≤ X)
  reach y hy := by
    rw [mul_add]
    have hρ : 0 ≤ ρ * v := (Nat.cast_nonneg k).trans hk
    rcases mem_union.mp hy with hy | hy
    · linarith [h.reach y hy]
    · have h1 : (d y : ℝ) ≤ d x + k := by exact_mod_cast hU y hy
      linarith [h.reach x hx]
  paid := by
    have h1 : (load d cap X (S ∪ U) r : ℝ) ≤
        load d cap X S r + k * min m cap := by
      exact_mod_cast (load_union_le S U).trans (Nat.add_le_add_left (load_le hxr hU hm) _)
    rw [mul_add]
    linarith [h.paid]

omit [Fintype V] [DecidableEq V] in
/-- If a level is empty and more than `cap - 1` sites are left, the next level begins. -/
theorem Inv.succ (h : Inv d cap X r₀ c₁ ρ B S w r) (hr : r < X) (hd : ∀ y ∈ S, r ≤ d y)
    (hc : cap ≤ #S) : Inv d cap X r₀ c₁ ρ B S w (r + 1) where
  nonneg := h.nonneg
  lt := h.lt
  level := h.level.trans (Nat.le_succ r)
  depth := h.depth
  reach := h.reach
  paid := by
    have h1 := h.paid
    rw [load_succ hr hd hc] at h1
    push_cast at h1 ⊢
    linarith

end Inv

end Counting

section Lengths
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*}

/-- The hypotheses on the weak product `G` of Section 17.4 on one patch. An entry `e` of the list `l`
is the gate `gate e` with the length `len e`. The sizes obey Eq. (422). For every sublist of gates of
length at most `w`, the cones have radius at most `C max(X^(1/8), w)`, in both directions. -/
structure WeakList (dist : V → V → ℕ) (C c : ℝ) (X : ℕ) (gate : E → Gate V q) (len : E → ℕ)
    (l : List E) : Prop where
  len_pos : ∀ e ∈ l, 1 ≤ len e
  len_le : ∀ e ∈ l, (len e : ℝ) ≤ C * X
  size_short : ∀ e ∈ l, (len e : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) → (gate e).size ≤ (X : ℝ) ^ (-100 : ℝ)
  size_long : ∀ e ∈ l, (X : ℝ) ^ (1 / 8 : ℝ) ≤ len e →
    (gate e).size ≤ Real.exp (-c * len e * Real.log X)
  length_le : l.length ≤ X ^ 4
  cone_subset : ∀ w : ℕ, 1 ≤ w → ∀ l' : List E, l'.Sublist l → (∀ e ∈ l', len e ≤ w) →
    ∀ Z : Finset V, cone (l'.map gate) Z ⊆ near dist Z (C * max ((X : ℝ) ^ (1 / 8 : ℝ)) w)
  cone_reverse_subset : ∀ w : ℕ, 1 ≤ w → ∀ l' : List E, l'.Sublist l → (∀ e ∈ l', len e ≤ w) →
    ∀ Z : Finset V, cone (l'.map gate).reverse Z ⊆ near dist Z (C * max ((X : ℝ) ^ (1 / 8 : ℝ)) w)

/-! ### Differences of ratios, length by length -/

/-- The gates of length at most `v`, in their original positions. -/
def upto (len : E → ℕ) (l : List E) (v : ℕ) : List E := l.filter fun e => decide (len e ≤ v)

section Pieces
variable {gate : E → Gate V q} {len : E → ℕ} {l : List E}

theorem upto_zero (h : ∀ e ∈ l, 1 ≤ len e) : upto len l 0 = [] :=
  List.filter_eq_nil_iff.mpr fun e he => by have := h e he; simp; omega

theorem upto_of_le {n : ℕ} (h : ∀ e ∈ l, len e ≤ n) : upto len l n = l :=
  List.filter_eq_self.mpr fun e he => by simpa using h e he

theorem upto_upto (v : ℕ) : (upto len l (v + 1)).filter (fun e => decide (len e ≤ v)) = upto len l v := by
  rw [upto, upto, List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  by_cases h : len e ≤ v
  · simp [h, Nat.le_succ_of_le h]
  · simp [h]

/-- The telescoping sum over the lengths. -/
theorem sum_pieces {n : ℕ} (h1 : ∀ e ∈ l, 1 ≤ len e) (hn : ∀ e ∈ l, len e ≤ n) (keep : E → Bool) :
    ∑ i ∈ range n, (ratio gate keep (upto len l i) - ratio gate keep (upto len l (i + 1))) =
      1 - ratio gate keep l := by
  rw [sum_range_sub' fun i => ratio gate keep (upto len l i), upto_zero h1, ratio_nil,
    upto_of_le hn]

/-- An increment contains a change of exactly that length. -/
theorem norm_piece_le {T η : ℝ} (hT : totalSize gate l ≤ T) (hη : 0 ≤ η) {i : ℕ}
    (hs : ∀ e ∈ l, len e = i + 1 → (gate e).size ≤ η) (keep : E → Bool) :
    ‖ratio gate keep (upto len l i) - ratio gate keep (upto len l (i + 1))‖ ≤
      4 * Real.exp (4 * T) * (l.length * η) := by
  have h1 : (upto len l (i + 1)).Sublist l := List.filter_sublist
  rw [← upto_upto i]
  refine (norm_ratio_sub_le gate keep _ _ ((totalSize_mono gate h1).trans hT)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (totalSize_le gate fun e he => ?_).trans (mul_le_mul_of_nonneg_right ?_ hη)
  · obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    obtain ⟨he3, he4⟩ := List.mem_filter.mp he1
    refine hs e he3 ?_
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at he2 he4
    omega
  · exact_mod_cast (List.length_filter_le _ _).trans (List.length_filter_le _ _)

variable {dist : V → V → ℕ} {C c : ℝ} {X : ℕ}

theorem WeakList.supportedOn_ratio (H : WeakList dist C c X gate len l)
    (tri : ∀ x y z, dist x z ≤ dist x y + dist y z) {w : ℕ} (hw : 1 ≤ w) {l' : List E}
    (hl : l'.Sublist l) (hlen : ∀ e ∈ l', len e ≤ w) {keep : E → Bool} {Z : Finset V}
    (hZ : Sourced gate keep l' Z) :
    SupportedOn (near dist Z (2 * C * max ((X : ℝ) ^ (1 / 8 : ℝ)) w)) (ratio gate keep l') := by
  refine (Transport.supportedOn_ratio l' hZ).mono ((H.cone_subset w hw l' hl hlen _).trans ?_)
  refine (near_mono (H.cone_reverse_subset w hw l' hl hlen Z) le_rfl).trans
    ((near_near tri _ _ _).trans (near_mono (subset_refl Z) (le_of_eq (by ring))))

theorem WeakList.supportedOn_piece (H : WeakList dist C c X gate len l)
    (tri : ∀ x y z, dist x z ≤ dist x y + dist y z) (i : ℕ) {keep : E → Bool} {Z : Finset V}
    (hZ : Sourced gate keep (upto len l (i + 1)) Z) :
    SupportedOn (near dist Z (2 * C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (i + 1 : ℕ)))
      (ratio gate keep (upto len l i) - ratio gate keep (upto len l (i + 1))) := by
  have h1 : ∀ e ∈ upto len l (i + 1), len e ≤ i + 1 := fun e he => by
    simpa using (List.mem_filter.mp he).2
  have h2 : (upto len l i).Sublist (upto len l (i + 1)) := by
    rw [← upto_upto i]
    exact List.filter_sublist
  refine (H.supportedOn_ratio tri (Nat.le_add_left 1 i) (h2.trans List.filter_sublist)
    (fun e he => h1 e (h2.subset he)) fun e he => hZ e (h2.subset he)).sub
    (H.supportedOn_ratio tri (Nat.le_add_left 1 i) List.filter_sublist h1 hZ)

end Pieces

end Lengths

section Constants
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*}

/-! ### The constants -/

/-- The lower bound on `X^(1/8)` used below. -/
def threshold (C c : ℝ) : ℝ :=
  3 + 200 / c + 24 * C + 12 * C / min (c / 2) 1 + 256 * C ^ 3

/-- The numerical facts about `x = s ^ 8` and `L = log x` used in the proof. -/
structure Numbers (C c s x L : ℝ) : Prop where
  s_pow : s ^ 8 = x
  three_le : 3 ≤ s
  c_mul : 200 ≤ c * s
  C_mul : 24 * C ≤ s
  lam_mul : 12 * C ≤ min (c / 2) 1 * s
  C_pow : 256 * C ^ 3 ≤ s
  exp_L : Real.exp L = x
  one_le_L : 1 ≤ L

theorem numbers {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) {X : ℕ}
    (h : threshold C c ≤ (X : ℝ) ^ (1 / 8 : ℝ)) :
    Numbers C c ((X : ℝ) ^ (1 / 8 : ℝ)) X (Real.log X) := by
  set s := (X : ℝ) ^ (1 / 8 : ℝ) with hs
  have hlam : 0 < min (c / 2) 1 := lt_min (by positivity) one_pos
  have h1 : 0 < 200 / c := by positivity
  have h2 : 0 < 12 * C / min (c / 2) 1 := by positivity
  have h3 : 0 < C ^ 3 := by positivity
  rw [threshold] at h
  have hs3 : 3 ≤ s := by linarith
  have hs8 : s ^ 8 = X := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have hx3 : (3 : ℝ) ≤ X := by
    rw [← hs8]
    calc (3 : ℝ) ≤ s := hs3
      _ = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨hs8, hs3, ?_, by linarith, ?_, by linarith, Real.exp_log (by linarith), ?_⟩
  · have : 200 / c ≤ s := by linarith
    rwa [div_le_iff₀ hc, mul_comm s] at this
  · have : 12 * C / min (c / 2) 1 ≤ s := by linarith
    rwa [div_le_iff₀ hlam, mul_comm s] at this
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]

theorem rpow_neg_eq_exp {X : ℕ} {L : ℝ} (h : Real.exp L = X) (hL : Real.log X = L) (a : ℝ) :
    (X : ℝ) ^ (-a) = Real.exp (-(a * L)) := by
  have hx : (0 : ℝ) < X := h ▸ Real.exp_pos L
  rw [Real.rpow_def_of_pos hx, hL]
  congr 1
  ring

section Tile
variable {dist : V → V → ℕ} {C c : ℝ} {X : ℕ} {gate : E → Gate V q} {len : E → ℕ} {l : List E}

/-- The bound (422) on the changes of length `v`. -/
def eta (c s L : ℝ) (v : ℕ) : ℝ := if (v : ℝ) < s then Real.exp (-(100 * L)) else Real.exp (-c * v * L)

/-- The cost of a piece at length `v`: one for the short lengths, and `v` otherwise. -/
def cost (s : ℝ) (v : ℕ) : ℝ := if (v : ℝ) < s then 1 else v

theorem one_le_cost {s : ℝ} (hs : 1 ≤ s) (v : ℕ) : 1 ≤ cost s v := by
  rw [cost]
  split_ifs with h
  · exact le_rfl
  · linarith

theorem eta_pos (c s L : ℝ) (v : ℕ) : 0 < eta c s L v := by
  rw [eta]
  split_ifs <;> exact Real.exp_pos _

/-- Eq. (432) for one length: the weighted bound of a piece. -/
theorem weighted_le {s x L : ℝ} (N : Numbers C c s x L) (v : ℕ) :
    2 * (8 * x ^ 4 * eta c s L v) * Real.exp (min (c / 2) 1 * L * cost s v) ≤
      16 * Real.exp (-(95 * L)) := by
  have hL := N.one_le_L
  have hx4 : x ^ 4 = Real.exp (4 * L) := by
    rw [← N.exp_L, ← Real.exp_nat_mul]
    norm_num
  rw [hx4]
  have key : ∀ a b : ℝ, 4 * L + a + b ≤ -(95 * L) →
      2 * (8 * Real.exp (4 * L) * Real.exp a) * Real.exp b ≤ 16 * Real.exp (-(95 * L)) :=
    fun a b h => by
      rw [show 2 * (8 * Real.exp (4 * L) * Real.exp a) * Real.exp b =
        16 * (Real.exp (4 * L) * Real.exp a * Real.exp b) by ring, ← Real.exp_add, ← Real.exp_add]
      gcongr
  rw [eta, cost]
  split_ifs with h
  · refine key _ _ ?_
    have : min (c / 2) 1 ≤ 1 := min_le_right _ _
    nlinarith
  · refine key _ _ ?_
    rw [not_lt] at h
    have h1 : min (c / 2) 1 ≤ c / 2 := min_le_left _ _
    have h2 := N.c_mul
    have h3 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hc : 0 ≤ c := by
      by_contra hc
      have := N.three_le
      nlinarith
    have h4 : 200 ≤ c * v := h2.trans (mul_le_mul_of_nonneg_left h hc)
    have h5 : min (c / 2) 1 * v ≤ c / 2 * v := mul_le_mul_of_nonneg_right h1 h3
    have h6 : (min (c / 2) 1 * v) * L ≤ (c / 2 * v) * L := mul_le_mul_of_nonneg_right h5 (by linarith)
    have h7 : 200 * L ≤ (c * v) * L := mul_le_mul_of_nonneg_right h4 (by linarith)
    linarith

theorem WeakList.size_le (H : WeakList dist C c X gate len l) {s L : ℝ}
    (hs : (X : ℝ) ^ (1 / 8 : ℝ) = s) (hL : Real.log X = L) (N : Numbers C c s X L) :
    ∀ e ∈ l, (gate e).size ≤ eta c s L (len e) := fun e he => by
  rw [eta]
  split_ifs with h
  · rw [← rpow_neg_eq_exp N.exp_L hL]
    exact H.size_short e he (by rwa [hs])
  · rw [← hL]
    exact H.size_long e he (by rw [hs]; exact not_lt.mp h)

theorem eta_le {s x L : ℝ} (N : Numbers C c s x L) (hc : 0 < c) (v : ℕ) :
    eta c s L v ≤ Real.exp (-(100 * L)) := by
  rw [eta]
  split_ifs with h
  · exact le_rfl
  · rw [not_lt] at h
    refine Real.exp_le_exp.mpr ?_
    have h4 : 200 ≤ c * v := N.c_mul.trans (mul_le_mul_of_nonneg_left h hc.le)
    nlinarith [N.one_le_L]

theorem WeakList.totalSize_le (H : WeakList dist C c X gate len l) (hc : 0 < c) {s L : ℝ}
    (hs : (X : ℝ) ^ (1 / 8 : ℝ) = s) (hL : Real.log X = L) (N : Numbers C c s X L) :
    totalSize gate l ≤ 1 / 8 := by
  refine (Transport.totalSize_le gate fun e he => (H.size_le hs hL N e he).trans
    (eta_le N hc _)).trans ?_
  have h1 : (l.length : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast H.length_le
  have hx4 : (X : ℝ) ^ 4 = Real.exp (4 * L) := by
    rw [← N.exp_L, ← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 3 ≥ 8 := by
    have := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  calc (l.length : ℝ) * Real.exp (-(100 * L)) ≤ Real.exp (4 * L) * Real.exp (-(100 * L)) := by
        rw [← hx4]; gcongr
    _ = Real.exp (-(96 * L)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith [N.one_le_L])
    _ ≤ 1 / 8 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2

theorem exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]

end Tile

end Constants

section OneTile
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*}

/-! ### The radii of the pieces -/

/-- The radius of a piece at length `v`. -/
def rad (C s : ℝ) (v : ℕ) : ℕ := ⌊3 * C * max s v⌋₊

/-- The budget. A term is dropped when its cost reaches this value. -/
def maxCost (C x : ℝ) : ℝ := x / (864 * C ^ 4)

section Radii
variable {C c s x L : ℝ}

theorem three_mul_le (hC : 1 ≤ C) : 3 * C ≤ 108 * C ^ 4 := by
  have : C ≤ C ^ 4 := by
    calc C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  linarith

theorem mul_maxCost (hC : 1 ≤ C) (x : ℝ) : 108 * C ^ 4 * maxCost C x = x / 8 := by
  have : 0 < C ^ 4 := by positivity
  rw [maxCost]
  field_simp
  ring

theorem Numbers.sq_le (N : Numbers C c s x L) : s ^ 2 ≤ x := by
  rw [← N.s_pow]
  exact pow_le_pow_right₀ (by linarith [N.three_le]) (by norm_num)

theorem Numbers.le_x (N : Numbers C c s x L) : s ≤ x := by
  have h := N.three_le
  exact (by nlinarith : s ≤ s ^ 2).trans N.sq_le

theorem rad_le (hC : 1 ≤ C) (hs : 0 ≤ s) (v : ℕ) : (rad C s v : ℝ) ≤ 3 * C * max s v :=
  Nat.floor_le (mul_nonneg (by linarith) (le_max_of_le_left hs))

theorem rad_le_cost (hC : 1 ≤ C) (hs : 1 ≤ s) (v : ℕ) :
    (rad C s v : ℝ) ≤ 3 * C * s * cost s v := by
  refine (rad_le hC (by linarith) v).trans ?_
  rw [mul_assoc (3 * C)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [cost]
  split_ifs with h
  · rw [max_eq_left h.le, mul_one]
  · rw [not_lt] at h
    rw [max_eq_right h]
    exact le_mul_of_one_le_left (Nat.cast_nonneg v) hs

/-- A short step reaches `O(X^(1/4))` sites at `O(X^(1/8))` radii. A long step at length `v` meets
`O(v)` radii. In both cases the cost pays for the blocked radii. -/
theorem rad_mul_le (hC : 1 ≤ C) (hs : 1 ≤ s) (v : ℕ) :
    (rad C s v : ℝ) * (min ⌊C * (1 + rad C s v) ^ 2⌋₊ (⌊s ^ 4⌋₊ + 1) : ℕ) ≤
      108 * C ^ 4 * (⌊s ^ 4⌋₊ + 1 : ℕ) * cost s v := by
  rw [Nat.cast_min]
  have hr := rad_le hC (by linarith : 0 ≤ s) v
  have hr0 : (0 : ℝ) ≤ rad C s v := Nat.cast_nonneg _
  have hcap : s ^ 4 ≤ (⌊s ^ 4⌋₊ + 1 : ℕ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  set cap : ℝ := ((⌊s ^ 4⌋₊ + 1 : ℕ) : ℝ) with hcapdef
  have hcap0 : 0 ≤ cap := Nat.cast_nonneg _
  rw [cost]
  split_ifs with h
  · rw [max_eq_left h.le] at hr
    have h1 : (⌊C * (1 + rad C s v) ^ 2⌋₊ : ℝ) ≤ C * (1 + rad C s v) ^ 2 :=
      Nat.floor_le (by positivity)
    have h2 : 1 + (rad C s v : ℝ) ≤ 6 * C * s := by nlinarith
    have h3 : C * (1 + (rad C s v : ℝ)) ^ 2 ≤ C * (6 * C * s) ^ 2 := by gcongr
    have h4 : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
    calc (rad C s v : ℝ) * min (⌊C * (1 + rad C s v) ^ 2⌋₊ : ℝ) cap
        ≤ (3 * C * s) * (C * (6 * C * s) ^ 2) :=
          mul_le_mul hr ((min_le_left _ _).trans (h1.trans h3))
            (le_min (Nat.cast_nonneg _) hcap0) (by positivity)
      _ = 108 * C ^ 4 * s ^ 3 := by ring
      _ ≤ 108 * C ^ 4 * cap := by gcongr; exact h4.trans hcap
      _ = 108 * C ^ 4 * cap * 1 := (mul_one _).symm
  · rw [not_lt] at h
    rw [max_eq_right h] at hr
    calc (rad C s v : ℝ) * min (⌊C * (1 + rad C s v) ^ 2⌋₊ : ℝ) cap ≤ (3 * C * v) * cap :=
          mul_le_mul hr (min_le_right _ _) (le_min (Nat.cast_nonneg _) hcap0) (by positivity)
      _ ≤ (108 * C ^ 4 * v) * cap := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (three_mul_le hC) (Nat.cast_nonneg v)) hcap0
      _ = 108 * C ^ 4 * cap * v := by ring

/-- A step within the budget moves the support by at most `X / 8`. -/
theorem rad_le_eighth (N : Numbers C c s x L) (hC : 1 ≤ C) {v : ℕ} (h : cost s v < maxCost C x) :
    (rad C s v : ℝ) ≤ x / 8 := by
  have hs := N.three_le
  refine (rad_le hC (by linarith) v).trans ?_
  have hC4 : 0 < C ^ 4 := by positivity
  rw [cost, maxCost] at h
  split_ifs at h with h1
  · rw [max_eq_left h1.le]
    nlinarith [N.C_mul, N.sq_le]
  · rw [max_eq_right (not_lt.mp h1)]
    rw [lt_div_iff₀ (by positivity)] at h
    have h2 : 3 * C * (v : ℝ) ≤ 108 * C ^ 4 * v :=
      mul_le_mul_of_nonneg_right (three_mul_le hC) (Nat.cast_nonneg v)
    linarith

/-- The first level is `X / 4`, rounded up. -/
theorem quarter_le (X : ℕ) : (X : ℝ) / 4 ≤ (X / 4 + 1 : ℕ) ∧ ((X / 4 + 1 : ℕ) : ℝ) ≤ X / 4 + 1 := by
  constructor
  · have : X ≤ 4 * (X / 4 + 1) := by omega
    have : (X : ℝ) ≤ 4 * (X / 4 + 1 : ℕ) := by exact_mod_cast this
    linarith
  · push_cast
    exact add_le_add (Nat.cast_div_le.trans_eq (by norm_num)) le_rfl

/-- Within the budget there is room for one more step inside the depth `X`. -/
theorem room {X : ℕ} (N : Numbers C c s X L) (hC : 1 ≤ C) {v : ℕ} (h : cost s v < maxCost C X) :
    ((X / 4 + 1 : ℕ) : ℝ) + 108 * C ^ 4 * maxCost C X + rad C s v ≤ X := by
  rw [mul_maxCost hC]
  linarith [rad_le_eighth N hC h, (quarter_le X).2, N.three_le, N.le_x]

/-- Eq. (432): the weighted sum over the choices of one factor. -/
theorem weighted_sum_le {X : ℕ} (N : Numbers C c s X L) (hC : 1 ≤ C) :
    ∑ i ∈ range ⌊C * X⌋₊, 2 * (8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) *
      Real.exp (min (c / 2) 1 * L * cost s (i + 1)) ≤ Real.exp (-(93 * L)) := by
  refine (sum_le_card_nsmul _ _ _ fun i _ => weighted_le N (i + 1)).trans ?_
  rw [card_range, nsmul_eq_mul]
  have h1 : (⌊C * X⌋₊ : ℝ) ≤ C * X := Nat.floor_le (by positivity)
  have h2 : 16 * C ≤ Real.exp L := by
    rw [N.exp_L]
    linarith [N.C_mul, N.le_x]
  calc (⌊C * X⌋₊ : ℝ) * (16 * Real.exp (-(95 * L))) ≤ (C * X) * (16 * Real.exp (-(95 * L))) := by
        gcongr
    _ = 16 * C * Real.exp L * Real.exp (-(95 * L)) := by rw [N.exp_L]; ring
    _ ≤ Real.exp L * Real.exp L * Real.exp (-(95 * L)) := by gcongr
    _ = Real.exp (-(93 * L)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

omit [DecidableEq V] in
/-- The support of a term has `O(X^4)` sites, so all the contractions together cost at most a factor
of two. -/
theorem card_mul_le {dist : V → V → ℕ} {X : ℕ} (N : Numbers C c s X L) (hC : 1 ≤ C)
    (grow : ∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) {D S : Finset V}
    (hD : (#D : ℝ) ≤ C * X ^ 2) (hS : S ⊆ near dist D X) :
    2 * #S * Real.exp (-(93 * L)) ≤ 1 := by
  classical
  have hL1 := N.one_le_L
  have hx1 : (1 : ℝ) ≤ X := by linarith [N.three_le, N.le_x]
  have h1 : (#S : ℝ) ≤ C * X ^ 2 * (C * (1 + X) ^ 2) := by
    refine le_trans ?_ ((card_near_le grow D X).trans (mul_le_mul_of_nonneg_right hD (by positivity)))
    exact_mod_cast card_le_card hS
  have h2 : C * (X : ℝ) ^ 2 * (C * (1 + X) ^ 2) ≤ 4 * C ^ 2 * X ^ 4 := by
    have : (1 + (X : ℝ)) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc C * (X : ℝ) ^ 2 * (C * (1 + X) ^ 2) ≤ C * (X : ℝ) ^ 2 * (C * (2 * X) ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : 8 * C ^ 2 ≤ Real.exp L := by
    rw [N.exp_L]
    have : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
    linarith [N.C_pow, N.le_x, pow_pos (by linarith : 0 < C) 3]
  have hx4 : (X : ℝ) ^ 4 = Real.exp (4 * L) := by
    rw [← N.exp_L, ← Real.exp_nat_mul]
    norm_num
  calc 2 * (#S : ℝ) * Real.exp (-(93 * L))
      ≤ 2 * (4 * C ^ 2 * X ^ 4) * Real.exp (-(93 * L)) := by gcongr; exact h1.trans h2
    _ = 8 * C ^ 2 * Real.exp (4 * L) * Real.exp (-(93 * L)) := by rw [hx4]; ring
    _ ≤ Real.exp L * Real.exp (4 * L) * Real.exp (-(93 * L)) := by gcongr
    _ = Real.exp (-(88 * L)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

end Radii

/-! ### The invariant with these constants -/

section TileInv
variable {d : V → ℕ} {C c s L : ℝ} {X : ℕ} {S : Finset V} {w : ℝ} {r : ℕ}

/-- The invariant of the process with the constants of this section. -/
abbrev TileInv (d : V → ℕ) (C s : ℝ) (X : ℕ) : Finset V → ℝ → ℕ → Prop :=
  Inv d (⌊s ^ 4⌋₊ + 1) X (X / 4 + 1) (108 * C ^ 4) (3 * C * s) (maxCost C X)

omit [Fintype V] [DecidableEq V] in
theorem TileInv.level_lt (h : TileInv d C s X S w r) (N : Numbers C c s X L) (hC : 1 ≤ C) :
    r < X := by
  have h1 := h.level_le (Nat.succ_pos _) (by positivity)
  rw [mul_maxCost hC] at h1
  exact_mod_cast (by linarith [(quarter_le X).2, N.three_le, N.le_x] : (r : ℝ) < X)

omit [Fintype V] [DecidableEq V] in
/-- Eq. (436): reaching the depth `X / 4` costs at least `X^(7/8) / (12 C)`. -/
theorem TileInv.card_le (h : TileInv d C s X S w r) (N : Numbers C c s X L) (hC : 1 ≤ C) (hc : 0 < c)
    (hd : ∀ x ∈ S, r ≤ d x) (hM : #S ≤ ⌊s ^ 4⌋₊) : s * #S ≤ min (c / 2) 1 * L * w := by
  have hs1 : 1 ≤ s := by linarith [N.three_le]
  have hL1 := N.one_le_L
  have hlam : 0 < min (c / 2) 1 := lt_min (by positivity) one_pos
  have hw := h.nonneg
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [card_empty, Nat.cast_zero, mul_zero]
    positivity
  have h1 : (X : ℝ) / 4 ≤ 3 * C * s * w := by
    refine (quarter_le X).1.trans (le_trans ?_ (h.reach y hy))
    exact_mod_cast h.level.trans (hd y hy)
  have h2 : (#S : ℝ) ≤ s ^ 4 := (Nat.cast_le.mpr hM).trans (Nat.floor_le (by positivity))
  have h3 : s ^ 7 ≤ 12 * C * w := by
    have h4 : s ^ 7 * s ≤ 12 * C * w * s := by
      calc s ^ 7 * s = X := by rw [← N.s_pow]; ring
        _ ≤ 12 * C * w * s := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have h5 : s ^ 5 ≤ min (c / 2) 1 * w := by
    have h6 : 12 * C * s ^ 5 ≤ 12 * C * (min (c / 2) 1 * w) := by
      calc 12 * C * s ^ 5 ≤ (min (c / 2) 1 * s) * s ^ 5 :=
            mul_le_mul_of_nonneg_right N.lam_mul (by positivity)
        _ ≤ (min (c / 2) 1 * s) * s ^ 5 * s := le_mul_of_one_le_right (by positivity) hs1
        _ = min (c / 2) 1 * s ^ 7 := by ring
        _ ≤ min (c / 2) 1 * (12 * C * w) := by gcongr
        _ = 12 * C * (min (c / 2) 1 * w) := by ring
    exact le_of_mul_le_mul_left h6 (by positivity)
  calc s * (#S : ℝ) ≤ s * s ^ 4 := by gcongr
    _ = s ^ 5 := by ring
    _ ≤ min (c / 2) 1 * w := h5
    _ ≤ min (c / 2) 1 * w * L := le_mul_of_one_le_right (by positivity) hL1
    _ = min (c / 2) 1 * L * w := by ring

omit [Fintype V] [DecidableEq V] in
/-- A starting term. The short pieces do not reach the first level, and the cost of a long piece pays
for the radii that it can block. -/
theorem TileInv.start (N : Numbers C c s X L) (hC : 1 ≤ C) {v : ℕ} (hd : ∀ y ∈ S, d y ≤ rad C s v)
    (hv : cost s v < maxCost C X) : TileInv d C s X S (cost s v) (X / 4 + 1) := by
  have hs1 : 1 ≤ s := by linarith [N.three_le]
  have hc1 := one_le_cost hs1 v
  have hd' : ∀ y ∈ S, (d y : ℝ) ≤ rad C s v := fun y hy => by exact_mod_cast hd y hy
  refine ⟨by linarith, hv, le_rfl, fun y hy => ?_, fun y hy => (hd' y hy).trans (rad_le_cost hC hs1 v),
    ?_⟩
  · have h1 := rad_le_eighth N hC hv
    exact_mod_cast (by linarith [hd' y hy, (Nat.cast_nonneg X : (0 : ℝ) ≤ X)] : (d y : ℝ) ≤ X)
  · rw [sub_self, mul_zero, add_zero]
    by_cases hvs : (v : ℝ) < s
    · have h2 : rad C s v < X / 4 + 1 := by
        have h1 := rad_le_eighth N hC hv
        exact_mod_cast (by linarith [(quarter_le X).1, N.three_le, N.le_x] :
          (rad C s v : ℝ) < (X / 4 + 1 : ℕ))
      have h3 := load_le (cap := ⌊s ^ 4⌋₊ + 1) (X := X) (k := 0) h2 hd le_rfl
      rw [zero_mul, Nat.le_zero] at h3
      rw [h3, Nat.cast_zero]
      positivity
    · have h3 := load_le (cap := ⌊s ^ 4⌋₊ + 1) (X := X) (r := X / 4 + 1) (a := 0)
        (k := rad C s v) (Nat.succ_pos _) (fun y hy => by simpa using hd y hy) le_rfl
      have h4 : (load d (⌊s ^ 4⌋₊ + 1) X S (X / 4 + 1) : ℝ) ≤ rad C s v * (⌊s ^ 4⌋₊ + 1 : ℕ) := by
        exact_mod_cast h3.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
      have h5 := rad_le hC (by linarith : 0 ≤ s) v
      rw [max_eq_right (not_lt.mp hvs)] at h5
      rw [show cost s v = (v : ℝ) from if_neg hvs]
      calc _ ≤ (rad C s v : ℝ) * (⌊s ^ 4⌋₊ + 1 : ℕ) := h4
        _ ≤ (3 * C * v) * (⌊s ^ 4⌋₊ + 1 : ℕ) := by gcongr
        _ ≤ (108 * C ^ 4 * v) * (⌊s ^ 4⌋₊ + 1 : ℕ) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (three_mul_le hC) (Nat.cast_nonneg v)) (Nat.cast_nonneg _)
        _ = _ := by ring

/-- One use of the second alternative in Eq. (431) with a piece at length `v`. -/
theorem TileInv.step {dist : V → V → ℕ} (h : TileInv d C s X S w r) (N : Numbers C c s X L)
    (hC : 1 ≤ C) (grow : ∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2)
    (hd : ∀ x y, d y ≤ d x + dist x y) {x : V} (hx : x ∈ S) (hxr : d x < r) {v : ℕ}
    (hlt : w + cost s v < maxCost C X) :
    TileInv d C s X (S ∪ near dist {x} (3 * C * max s v)) (w + cost s v) r := by
  have hs1 : 1 ≤ s := by linarith [N.three_le]
  have hU : ∀ y ∈ near dist {x} (3 * C * max s v), dist x y ≤ rad C s v := fun y hy => by
    obtain ⟨z, hz, h2⟩ := mem_near.mp hy
    rw [mem_singleton.mp hz] at h2
    exact Nat.le_floor h2
  refine h.union (Nat.succ_pos _) (by positivity) hx hxr (k := rad C s v)
    (m := ⌊C * (1 + rad C s v) ^ 2⌋₊) (fun y hy => (hd x y).trans (Nat.add_le_add_left (hU y hy) _))
    (Nat.le_floor (le_trans ?_ (grow x (rad C s v)))) (zero_le_one.trans (one_le_cost hs1 v))
    (rad_le_cost hC hs1 v) ?_ (room N hC (lt_of_le_of_lt (by linarith [h.nonneg]) hlt)) hlt
  · exact Nat.cast_le.mpr (card_le_card fun y hy => mem_filter.mpr ⟨mem_univ y, hU y hy⟩)
  · exact_mod_cast rad_mul_le hC hs1 v

end TileInv

/-! ### The rewriting on one tile -/

section Tile
variable {dist : V → V → ℕ} {C c s L : ℝ} {X : ℕ} {gate : E → Gate V q} {len : E → ℕ} {l : List E}

theorem WeakList.norm_gram_le (H : WeakList dist C c X gate len l) (hc : 0 < c)
    (hs : (X : ℝ) ^ (1 / 8 : ℝ) = s) (hL : Real.log X = L) (N : Numbers C c s X L) :
    ‖(gp gate l)ᴴ * gp gate l‖ ≤ 2 := by
  have h1 := (norm_gp_le gate l).trans (Real.exp_le_exp.mpr (H.totalSize_le hc hs hL N))
  have h2 : Real.exp (1 / 8) * Real.exp (1 / 8) ≤ Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by norm_num)
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact ((mul_le_mul h1 h1 (norm_nonneg _) (Real.exp_pos _).le).trans h2).trans exp_half_le

/-- The norm of the increment at length `i + 1`. -/
theorem WeakList.norm_piece_le (H : WeakList dist C c X gate len l) (hc : 0 < c)
    (hs : (X : ℝ) ^ (1 / 8 : ℝ) = s) (hL : Real.log X = L) (N : Numbers C c s X L)
    (keep : E → Bool) (i : ℕ) :
    ‖ratio gate keep (upto len l i) - ratio gate keep (upto len l (i + 1))‖ ≤
      8 * (X : ℝ) ^ 4 * eta c s L (i + 1) := by
  have h0 := (eta_pos c s L (i + 1)).le
  refine (Transport.norm_piece_le (H.totalSize_le hc hs hL N) h0 (fun e he hei => ?_) keep).trans ?_
  · rw [← hei]
    exact H.size_le hs hL N e he
  · have h1 : (l.length : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast H.length_le
    have h2 : Real.exp (4 * (1 / 8)) ≤ 2 := by
      rw [show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num]
      exact exp_half_le
    calc 4 * Real.exp (4 * (1 / 8)) * (l.length * eta c s L (i + 1))
        ≤ 4 * 2 * ((X : ℝ) ^ 4 * eta c s L (i + 1)) := by gcongr
      _ = _ := by ring

/-- The rewriting of `F₋ F⁻¹ - 1`. The product `G₋` keeps the gates with `keep`, and the deleted gates
are near the tile `D`. -/
theorem tile_rewrites {D I : Finset V} (tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (grow : ∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) (hC : 1 ≤ C) (hc : 0 < c)
    (H : WeakList dist C c X gate len l) (hD : (#D : ℝ) ≤ C * X ^ 2) (hI : near dist D X ⊆ I)
    {keep : E → Bool}
    (hkeep : ∀ e ∈ l, keep e = false → (gate e).supp ⊆ near dist D (C * len e))
    (hs : (X : ℝ) ^ (1 / 8 : ℝ) = s) (hL : Real.log X = L) (N : Numbers C c s X L) :
    Rewrites I ((gp gate l)ᴴ * gp gate l) ⌊s ^ 4⌋₊ s (fun _ => ratio gate keep l - 1)
      (Real.exp (-(80 * L))) (Real.exp (-(min (c / 2) 1 * maxCost C X * L))) := by
  obtain ⟨d, hd1, hd2, hd3⟩ := exists_depth tri D X
  have hs1 : 1 ≤ s := by linarith [N.three_le]
  have hL1 := N.one_le_L
  have hlam : 0 < min (c / 2) 1 := lt_min (by positivity) one_pos
  set lam := min (c / 2) 1 with hlamdef
  set B := maxCost C X with hB
  set n := ⌊C * X⌋₊ with hn
  have hκ := weighted_sum_le N hC
  have hlen : ∀ e ∈ l, len e ≤ n := fun e he => Nat.le_floor (H.len_le e he)
  have hnorm := H.norm_piece_le hc hs hL N
  -- the process
  have main := rewrites_of_invariant (I := I) (M := ⌊s ^ 4⌋₊) (h := s) (H.norm_gram_le hc hs hL N)
    (gram_inv gate l) (n := n)
    (K := fun x i => ratio gate (fun e => decide (x ∉ (gate e).supp)) (upto len l i) -
      ratio gate (fun e => decide (x ∉ (gate e).supp)) (upto len l (i + 1)))
    (ball := fun x i => near dist {x} (3 * C * max s (i + 1 : ℕ)))
    (k := fun i => 8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) (cost := fun i => cost s (i + 1))
    (d := d) (Inv := TileInv d C s X) (l := lam * L) (B := B) (κ := Real.exp (-(93 * L))) (X := X)
    (fun x _ => ⟨_, supportedOn_gram_miss (gate := gate) x l, by
      rw [sum_pieces H.len_pos hlen, ratio_eq]⟩)
    ?_ (fun i _ => one_le_cost hs1 _) (by positivity) (Real.exp_pos _).le hκ
    (fun S w r h => ⟨fun y hy => hI (hd3 y (h.depth y hy)),
      card_mul_le N hC grow hD fun y hy => hd3 y (h.depth y hy), h.level_lt N hC⟩)
    (fun S w r x h _ _ => h.erase x)
    (fun S w r x i _ h hx hxr hlt => h.step N hC grow hd1 hx hxr hlt)
    (fun S w r h hS hM => h.succ (h.level_lt N hC) hS hM)
    (fun S w r h hS hM => h.card_le N hC hc hS hM)
  swap
  · intro x _ i _
    refine ⟨?_, hnorm _ i⟩
    have h1 := H.supportedOn_piece tri i (Z := {x})
      (keep := fun e => decide (x ∉ (gate e).supp)) fun e _ he => .inl (by
        rw [disjoint_singleton_right]
        simpa using he)
    rw [hs] at h1
    refine h1.mono (near_mono (subset_refl _) ?_)
    have : 0 ≤ max s ((i + 1 : ℕ) : ℝ) := le_max_of_le_left (by linarith)
    gcongr
    norm_num
  -- the starting terms
  have start : ∀ i ∈ range n, Rewrites I ((gp gate l)ᴴ * gp gate l) ⌊s ^ 4⌋₊ s
      (fun _ => ratio gate keep (upto len l (i + 1)) - ratio gate keep (upto len l i))
      (2 * (8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) * Real.exp (lam * L * cost s (i + 1)))
      (4 * (8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) * Real.exp (lam * L * (cost s (i + 1) - B))) := by
    intro i _
    have h0 := (eta_pos c s L (i + 1)).le
    have hc1 := one_le_cost hs1 (i + 1)
    refine main ⌈B⌉₊ (cost s (i + 1)) (near dist D (3 * C * max s (i + 1 : ℕ))) (X / 4 + 1) _ _
      (by linarith [Nat.le_ceil B])
      (TileInv.start N hC fun y hy => Nat.le_floor (hd2 _ y hy)) (by positivity) fun ξ _ => ⟨?_, ?_⟩
    · have h1 := (H.supportedOn_piece tri i (Z := near dist D (C * (i + 1 : ℕ))) (keep := keep)
        fun e he hke => .inr ?_).neg
      · rw [neg_sub, hs] at h1
        refine h1.mono ((near_near tri _ _ _).trans (near_mono (subset_refl D) ?_))
        have : ((i + 1 : ℕ) : ℝ) ≤ max s ((i + 1 : ℕ) : ℝ) := le_max_right _ _
        nlinarith
      · obtain ⟨he1, he2⟩ := List.mem_filter.mp he
        refine (hkeep e he1 hke).trans (near_mono (subset_refl D) ?_)
        have : (len e : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (by simpa using he2)
        gcongr
    · rw [norm_sub_rev]
      exact hnorm keep i
  refine (Rewrites.sum (A := fun _ => ratio gate keep l - 1) start fun ξ _ => ?_).mono ?_ ?_
  · rw [← map_sum]
    congr 1
    rw [← neg_sub 1, ← sum_pieces H.len_pos hlen keep, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => neg_sub _ _
  · exact hκ.trans (Real.exp_le_exp.mpr (by linarith))
  · have e1 : ∑ i ∈ range n, 4 * (8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) *
        Real.exp (lam * L * (cost s (i + 1) - B)) = 2 * Real.exp (-(lam * B * L)) *
          ∑ i ∈ range n, 2 * (8 * (X : ℝ) ^ 4 * eta c s L (i + 1)) *
            Real.exp (lam * L * cost s (i + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show lam * L * (cost s (i + 1) - B) = -(lam * B * L) + lam * L * cost s (i + 1) by ring,
        Real.exp_add]
      ring
    have h2 : 2 * Real.exp (-(93 * L)) ≤ 1 := by
      have h3 : Real.exp (-(93 * L)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le two_pos (by linarith [Real.exp_one_gt_d9])
      linarith
    rw [e1]
    calc _ ≤ 2 * Real.exp (-(lam * B * L)) * Real.exp (-(93 * L)) := by gcongr
      _ = Real.exp (-(lam * B * L)) * (2 * Real.exp (-(93 * L))) := by ring
      _ ≤ Real.exp (-(lam * B * L)) * 1 := by gcongr
      _ = _ := mul_one _

end Tile

end OneTile

end Transport

/-! ### Lemma 26 -/

open Transport in
/-- **Lemma 26 (moving a change through a partial trace).** Let `G` be the ordered product of the
weak gates of the list `l`, and let `G₋` be the product without the marked gates, which are centered
in the tile `D`. Put `F = G† G` and `F₋ = G₋† G₋`. The correction terms `W α ξ` live on sets `S α` of
at most `X^(1/2)` sites in `I`. The sets `S α` and the bounds `b α` do not depend on the density `ξ`.
They satisfy Eq. (428), and the Hermitian matrix `Ω = ξ_I + ∑ W α ξ ⊗ ξ_(I \ S α)` satisfies
Eq. (429). -/
theorem transport {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) : ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {E : Type*} {dist : V → V → ℕ} {X : ℕ}
      {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
      {D I : Finset V}, X₀ ≤ X →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → near dist D X ⊆ I →
      ∃ (𝒜 : Type) (_ : Fintype 𝒜) (S : 𝒜 → Finset V) (b : 𝒜 → ℝ)
        (W : 𝒜 → (V → Matrix (Fin q) (Fin q) ℂ) → Op V q),
        (∀ α, S α ⊆ I ∧ (#(S α) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ 0 ≤ b α) ∧
        ∑ α, Real.exp ((X : ℝ) ^ (1 / 8 : ℝ) * #(S α)) * b α ≤ (X : ℝ) ^ (-10 : ℝ) ∧
        ∀ ξ : V → Matrix (Fin q) (Fin q) ℂ, (∀ x ∈ I, (ξ x).PosSemidef ∧ (ξ x).trace = 1) →
          (∀ α, (W α ξ).IsHermitian ∧ SupportedOn (S α) (W α ξ) ∧ ‖W α ξ‖ ≤ b α) ∧
          ‖ptrace I ((prodDens I ξ + ∑ α, W α ξ * prodDens (I \ S α) ξ) *
                ((gprod (l.map gate))ᴴ * gprod (l.map gate))) -
              ptrace I (prodDens I ξ * ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
                gprod ((l.filter fun e => ¬ mark e).map gate)))‖ ≤
            Real.exp (-c' * X * Real.log X) := by
  have hlam : 0 < min (c / 2) 1 := lt_min (by positivity) one_pos
  have hC4 : 0 < C ^ 4 := by positivity
  refine ⟨⌈threshold C c ^ 8⌉₊, min (c / 2) 1 / (864 * C ^ 4), by positivity, ?_⟩
  intro V _ _ q E dist X gate len l mark _ D I hX tri grow H hmark hD hI
  -- the size of `X`
  have hth : 0 ≤ threshold C c := by
    rw [threshold]
    positivity
  have h8 : threshold C c ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : threshold C c ^ 8 ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast hX)
    calc threshold C c = (threshold C c ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hth]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have N := numbers hC hc h8
  obtain ⟨𝒜, _, S, b, W, h1, h2, h3⟩ := tile_rewrites tri grow hC hc H hD hI
    (keep := fun e => decide (¬ mark e)) (fun e he hk => hmark e he (by simpa using hk)) rfl rfl N
  set F := (gp gate l)ᴴ * gp gate l with hF
  set F' := (gp gate (l.filter fun e => decide (¬ mark e)))ᴴ *
    gp gate (l.filter fun e => decide (¬ mark e)) with hF'
  have hFH : F.IsHermitian := isHermitian_conjTranspose_mul_self _
  have hFH' : F'.IsHermitian := isHermitian_conjTranspose_mul_self _
  have hsq : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 4 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  refine ⟨𝒜, inferInstance, S, b, fun α ξ => hermPart (prodDens (S α) ξ * W α ξ),
    fun α => ⟨(h1 α).1, ?_, (h1 α).2.2⟩, ?_, fun ξ hξ => ⟨fun α => ⟨hermPart_isHermitian _, ?_, ?_⟩, ?_⟩⟩
  · rw [← hsq]
    exact (Nat.cast_le.mpr (h1 α).2.1).trans (Nat.floor_le (by positivity))
  · refine h2.trans ?_
    rw [rpow_neg_eq_exp N.exp_L rfl]
    exact Real.exp_le_exp.mpr (by linarith [N.one_le_L])
  · exact supportedOn_hermPart ((supportedOn_prodDens (S α) ξ).mul ((h3 ξ hξ).1 α).1)
  · have hd : IsDens (S α) ξ := fun x hx => hξ x ((h1 α).1 hx)
    exact (norm_hermPart_le _).trans ((norm_mul_le _ _).trans
      ((mul_le_mul hd.norm_le ((h3 ξ hξ).1 α).2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  · -- both partial traces are Hermitian
    have hT1 : ptrace I (prodDens I ξ * F) = hermPart (inputTrace I F ξ 1) := by
      rw [inputTrace_apply, Matrix.one_mul, hermPart_eq_self (ptrace_prodDens_isHermitian hξ hFH)]
    have hT2 : ptrace I (prodDens I ξ * F') =
        hermPart (inputTrace I F ξ (ratio gate (fun e => decide (¬ mark e)) l)) := by
      rw [inputTrace_apply, ratio_eq, Matrix.mul_assoc, gram_inv, Matrix.mul_one,
        hermPart_eq_self (ptrace_prodDens_isHermitian hξ hFH')]
    have hsum : ptrace I ((prodDens I ξ +
        ∑ α, hermPart (prodDens (S α) ξ * W α ξ) * prodDens (I \ S α) ξ) * F) =
        hermPart (inputTrace I F ξ 1 + ∑ α, inputTrace I F ξ (W α ξ)) := by
      rw [Matrix.add_mul, map_add, hT1, Matrix.sum_mul, map_sum, hermPart_add, hermPart_sum]
      congr 1
      exact sum_congr rfl fun α _ => ptrace_hermPart hξ hFH (h1 α).1 ((h3 ξ hξ).1 α).1
    change ‖ptrace I ((prodDens I ξ + ∑ α, hermPart (prodDens (S α) ξ * W α ξ) * prodDens (I \ S α) ξ) * F) -
      ptrace I (prodDens I ξ * F')‖ ≤ _
    rw [hsum, hT2, ← hermPart_sub]
    refine (norm_hermPart_le _).trans ?_
    have h4 := (h3 ξ hξ).2
    rw [map_sub] at h4
    rw [norm_sub_rev]
    refine le_trans (le_of_eq (congrArg norm ?_)) (h4.trans_eq (congrArg Real.exp (by rw [maxCost]; ring)))
    abel

end GibbsDepth
