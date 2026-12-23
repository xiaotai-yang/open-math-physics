import GibbsDepth.RegisterChannels
import GibbsDepth.StripBounds

/-!
# Section 9.4: moving one end to its copy

Let `Ω` be a density on registers that are divided into `A`, `B` and `C`, and list the registers of `A` as
`a_1, …, a_n` in a list `l`. Before step `j` the sites `A_j = {a_j, …, a_n}` are still at the end, and the
buffer is `B_j = B ∪ {a_1, …, a_{j-1}}`, Eq. (147). In Lean these are `endAt l j` and `bufferAt B l j`, with
steps counted from zero. All results hold for every density, singular ones included, and `D` is any bound for
`1 + log dim` of a single register in `A`.

* `rootOf M` and `invRootOf M` are `√M` and `M^{-1/2}`, inverted on the support. `rootOn S Ω` and
  `invRootOn S Ω` are the ones of the reduction `Ω_S`, extended by the identity. By `rootOf_unique` any
  positive semidefinite square root is `rootOf M`.
* `hs_rootOf_sub_unrotated_le` is the first line of Eq. (153), from the interpolation (148) and the one-site
  estimate (149), (150):
  `‖√Ω - √Ω_{AB} Ω_B^{-1/2} √Ω_{BC}‖₂ ≤ 11 D ∑_j I(A_j : C | B_j)^{1/3}`.
* `cmi_canonical_both_le` is the last line of Eq. (153). In the canonical vector `vec √Ω` the information
  between the ends with their copies, given the original registers in `B` only, is at most
  `14 D ∑_j (∑_{k ≥ j} D I(A_k : C | B_k)^{1/3})^{1/2}`.
* `hs_rootOf_sub_unrotated_le_two` and `cmi_canonical_both_le_two` are the versions with two distances.

## The isometry (204)

* `emission σ w` is the isometry `V x = √σ (λ^{-1/2} x ⊗ vec 1)` for a state `σ` on a memory and its
  complement, where `λ` is the reduction to the memory. The letter `w` only matters on the kernel of `λ`,
  where `V x = x ⊗ |w w⟩`. The output index is `(memory, (complement, copy of the complement))`.
* `memoryForm M` is `vec M`, read as an operator from the copy of the memory to the other registers. On the
  canonical purification `V` gives the canonical vector: `emission_mul_rootOf`.
* `idOn h V` acts as `V` on the registers `S ⊆ Q` and as the identity on the rest of `Q`.
* `hs_emission_sub_le`: for `A ⊆ Q` the isometry of the reduction of `σ` to `(Q \ A) ∪ Qᶜ`, tensored with the
  identity on `A`, replaces `V` at the cost `e_A ≤ 11 D ∑_j I(A_j : Qᶜ | B_j)^{1/3}` with `B_j` built from
  `Q \ A`. `exists_isometry_idOn` is the existence statement, and `exists_isometry_vnorm_le` is the same for
  vectors on the registers and their copies, with `vecJoint (rootOf σ)`.
* `trNorm_isometry_sub_le` is the cost `2 e_A` in trace norm with an arbitrary reference. `emit Q E V` is the
  channel that applies `V` to the memory registers `Q` of a larger family and writes the emission into the
  registers `E`. `trNorm_marg_emit_sub_le` removes such an emission.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

/-! ### Square roots of reductions -/

namespace Reg
open Registers

section Roots
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {M N : Matrix n n ℂ}

open _root_.Classical in
/-- `√M` for a positive semidefinite matrix `M`, and zero for other matrices. -/
def rootOf (M : Matrix n n ℂ) : Matrix n n ℂ := if h : M.PosSemidef then hermFn h.1 Real.sqrt else 0

open _root_.Classical in
/-- `M^{-1/2}` on the support of a positive semidefinite matrix `M`, and zero on its kernel. -/
def invRootOf (M : Matrix n n ℂ) : Matrix n n ℂ :=
  if h : M.PosSemidef then hermFn h.1 fun x => (√x)⁻¹ else 0

/-- The projection onto the support of a positive semidefinite matrix. -/
def suppOf (M : Matrix n n ℂ) : Matrix n n ℂ := rootOf M * invRootOf M

theorem rootOf_eq (h : M.PosSemidef) : rootOf M = hermFn h.1 Real.sqrt := dif_pos h

theorem invRootOf_eq (h : M.PosSemidef) : invRootOf M = hermFn h.1 fun x => (√x)⁻¹ := dif_pos h

theorem rootOf_posSemidef (M : Matrix n n ℂ) : (rootOf M).PosSemidef := by
  by_cases h : M.PosSemidef
  · rw [rootOf_eq h]
    exact hermFn_posSemidef h.1 fun _ => Real.sqrt_nonneg _
  · rw [rootOf, dif_neg h]
    exact .zero

theorem rootOf_isHermitian (M : Matrix n n ℂ) : (rootOf M).IsHermitian := (rootOf_posSemidef M).1

theorem invRootOf_isHermitian (M : Matrix n n ℂ) : (invRootOf M).IsHermitian := by
  by_cases h : M.PosSemidef
  · rw [invRootOf_eq h]
    exact hermFn_isHermitian h.1 _
  · rw [invRootOf, dif_neg h]
    exact isHermitian_zero

theorem rootOf_mul_self (h : M.PosSemidef) : rootOf M * rootOf M = M := by
  rw [rootOf_eq h]
  exact hermFn_sqrt_sq h

theorem rootOf_mul_conjTranspose (h : M.PosSemidef) : rootOf M * (rootOf M)ᴴ = M := by
  rw [(rootOf_isHermitian M).eq, rootOf_mul_self h]

/-- `rootOf M` is the only positive semidefinite square root of `M`. -/
theorem rootOf_unique (hN : N.PosSemidef) (h : N * N = M) : rootOf M = N := by
  have hM : M.PosSemidef := by
    rw [← h]
    nth_rewrite 2 [← hN.1.eq]
    exact posSemidef_self_mul_conjTranspose N
  exact posSemidef_sqrt_unique hN (rootOf_posSemidef M) (by rw [rootOf_mul_self hM, h])

theorem rootOf_submatrix (e : m ≃ n) (h : M.PosSemidef) :
    rootOf (M.submatrix e e) = (rootOf M).submatrix e e :=
  rootOf_unique ((rootOf_posSemidef M).submatrix e) (by rw [submatrix_mul_equiv, rootOf_mul_self h])

theorem invRootOf_submatrix (e : m ≃ n) (h : M.PosSemidef) :
    invRootOf (M.submatrix e e) = (invRootOf M).submatrix e e := by
  rw [invRootOf_eq h, invRootOf_eq (h.submatrix e)]
  exact matReindex_hermFn e h.1 _ _

theorem invRootOf_mul_rootOf (M : Matrix n n ℂ) : invRootOf M * rootOf M = suppOf M := by
  by_cases h : M.PosSemidef
  · rw [suppOf, rootOf_eq h, invRootOf_eq h, hermFn_mul, hermFn_mul]
    congr 1
    funext x
    exact mul_comm _ _
  · rw [suppOf, rootOf, dif_neg h, Matrix.mul_zero, Matrix.zero_mul]

theorem suppOf_isHermitian (M : Matrix n n ℂ) : (suppOf M).IsHermitian := by
  rw [IsHermitian, suppOf, conjTranspose_mul, (rootOf_isHermitian M).eq, (invRootOf_isHermitian M).eq,
    invRootOf_mul_rootOf, suppOf]

theorem suppOf_eq (h : M.PosSemidef) : suppOf M = hermFn h.1 fun x => √x * (√x)⁻¹ := by
  rw [suppOf, rootOf_eq h, invRootOf_eq h, hermFn_mul]

theorem suppOf_mul_self (M : Matrix n n ℂ) : suppOf M * suppOf M = suppOf M := by
  by_cases h : M.PosSemidef
  · rw [suppOf_eq h, hermFn_mul]
    congr 1
    funext x
    by_cases hx : √x = 0
    · simp [hx]
    · simp [mul_inv_cancel₀ hx]
  · simp [suppOf, rootOf, dif_neg h]

theorem rootOf_mul_suppOf (M : Matrix n n ℂ) : rootOf M * suppOf M = rootOf M := by
  by_cases h : M.PosSemidef
  · rw [suppOf_eq h, rootOf_eq h, hermFn_mul]
    congr 1
    funext x
    by_cases hx : √x = 0
    · simp [hx]
    · rw [mul_inv_cancel₀ hx, mul_one]
  · simp [suppOf, rootOf, dif_neg h]

theorem suppOf_mul_rootOf (M : Matrix n n ℂ) : suppOf M * rootOf M = rootOf M := by
  have h := congrArg conjTranspose (rootOf_mul_suppOf M)
  rwa [conjTranspose_mul, (rootOf_isHermitian M).eq, (suppOf_isHermitian M).eq] at h

theorem mul_suppOf (h : M.PosSemidef) : M * suppOf M = M := by
  nth_rewrite 1 [← rootOf_mul_self h]
  rw [Matrix.mul_assoc, rootOf_mul_suppOf, rootOf_mul_self h]

theorem invRootOf_mul_mul (h : M.PosSemidef) : invRootOf M * M * invRootOf M = suppOf M := by
  have e : invRootOf M * M * invRootOf M = (invRootOf M * rootOf M) * (rootOf M * invRootOf M) := by
    nth_rewrite 2 [← rootOf_mul_self h]
    simp only [Matrix.mul_assoc]
  rw [e, invRootOf_mul_rootOf, ← suppOf, suppOf_mul_self]

theorem invRootOf_mul_suppOf (M : Matrix n n ℂ) :
    invRootOf M * suppOf M = invRootOf M := by
  by_cases h : M.PosSemidef
  · rw [suppOf_eq h, invRootOf_eq h, hermFn_mul]
    congr 1
    funext x
    by_cases hx : √x = 0
    · simp [hx]
    · rw [mul_inv_cancel₀ hx, mul_one]
  · simp [invRootOf, dif_neg h]

theorem opNorm_suppOf_le (M : Matrix n n ℂ) : ‖suppOf M‖ ≤ 1 := by
  by_cases h : M.PosSemidef
  · rw [suppOf_eq h]
    refine norm_hermFn_le h.1 zero_le_one fun i => ?_
    by_cases hx : √(h.1.eigenvalues i) = 0
    · simp [hx]
    · simp [mul_inv_cancel₀ hx]
  · simp [suppOf, rootOf, dif_neg h]

theorem rootOf_posDef (h : M.PosDef) : (rootOf M).PosDef := by
  rw [rootOf_eq h.posSemidef]
  exact hermFn_posDef h.1 fun i => Real.sqrt_pos.mpr (h.eigenvalues_pos i)

/-- The support of a faithful state is everything. -/
theorem suppOf_of_posDef (h : M.PosDef) : suppOf M = 1 := by
  rw [suppOf_eq h.posSemidef]
  exact hermFn_eq_one_of_forall h.1 fun i =>
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (h.eigenvalues_pos i)).ne'

end Roots

section RootOn
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)]

/-- `√ρ_S`, as an operator on all registers. -/
def rootOn (S : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) : Matrix (Joint R) (Joint R) ℂ :=
  place S (rootOf (marg S ρ))

/-- `ρ_S^{-1/2}`, inverted on the support, as an operator on all registers. -/
def invRootOn (S : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) : Matrix (Joint R) (Joint R) ℂ :=
  place S (invRootOf (marg S ρ))

theorem rootOn_isHermitian (S : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (rootOn S ρ).IsHermitian := by
  rw [IsHermitian, rootOn, ← place_conjTranspose, (rootOf_isHermitian _).eq]

theorem invRootOn_isHermitian (S : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (invRootOn S ρ).IsHermitian := by
  rw [IsHermitian, invRootOn, ← place_conjTranspose, (invRootOf_isHermitian _).eq]

end RootOn

end Reg

/-! ### Technical lemmas -/

namespace PairedInformation
open Reg Registers

section Fold
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/-- The operator `1 ⊗ Y` on `ABC`, for `Y` on `BC`. -/
def onTail (Y : Matrix (B × C) (B × C) ℂ) : Matrix ((A × B) × C) ((A × B) × C) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)

/-- A matrix on `ABC` as an operator from the columns on `B`, `C` and the rows on `C` to the rows on `AB`
and the columns on `A`. -/
def fold (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) : Matrix ((A × B) × A) ((C × B) × C) ℂ :=
  of fun p q => W (p.1, q.1.1) ((p.2, q.1.2), q.2)

/-- The left factor of `fold`. -/
def foldL (M : Matrix (A × B) (A × B) ℂ) : Matrix ((A × B) × A) B ℂ := of fun p b => M p.1 (p.2, b)

/-- The right factor of `fold`. -/
def foldR (Y : Matrix (B × C) (B × C) ℂ) : Matrix B ((C × B) × C) ℂ :=
  of fun b q => Y (b, q.1.1) (q.1.2, q.2)

omit [DecidableEq B] in
theorem fold_mul (M : Matrix (A × B) (A × B) ℂ) (Y : Matrix (B × C) (B × C) ℂ) :
    fold (M ⊗ₖ (1 : Matrix C C ℂ) * onTail Y) = foldL M * foldR Y := by
  ext ⟨⟨a, b⟩, a'⟩ ⟨⟨c, b'⟩, c'⟩
  simp only [fold, foldL, foldR, onTail, of_apply, mul_apply, submatrix_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, one_apply]
  rw [sum_eq_single a' (fun x _ hx => sum_eq_zero fun y _ => sum_eq_zero fun z _ => by simp [hx])
    (by simp)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single c (fun z _ hz => by simp [hz.symm]) (by simp)]
  simp

omit [DecidableEq B] in
theorem foldL_mul (M : Matrix (A × B) (A × B) ℂ) (T : Matrix B B ℂ) :
    foldL M * T = foldL (M * ((1 : Matrix A A ℂ) ⊗ₖ T)) := by
  ext ⟨⟨a, b⟩, a'⟩ b'
  simp only [foldL, of_apply, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  rw [sum_eq_single a' (fun x _ hx => sum_eq_zero fun y _ => by simp [hx]) (by simp)]
  simp

omit [DecidableEq A] [DecidableEq B] in
theorem foldL_gram (M : Matrix (A × B) (A × B) ℂ) : (foldL M)ᴴ * foldL M = matPtrace1 (Mᴴ * M) := by
  ext b b'
  simp only [foldL, matPtrace1, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

omit [DecidableEq B] [DecidableEq C] in
theorem foldR_gram (Y : Matrix (B × C) (B × C) ℂ) : foldR Y * (foldR Y)ᴴ = matPtrace2 (Y * Yᴴ) := by
  ext b b'
  simp only [foldR, matPtrace2, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem hs_fold (W : Matrix ((A × B) × C) ((A × B) × C) ℂ) : matHsNorm (fold W) = matHsNorm W := by
  rw [matHsNorm, matHsNorm, matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  congr 1
  simp only [fold, of_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact sum_comm

omit [DecidableEq B] [DecidableEq C] in
theorem hs_foldR (Y : Matrix (B × C) (B × C) ℂ) : matHsNorm (foldR Y) = matHsNorm Y := by
  rw [matHsNorm, matHsNorm, matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  congr 1
  simp only [foldR, of_apply, Fintype.sum_prod_type]

theorem opNorm_le_one_of_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {V : Matrix m n ℂ} (h : ‖Vᴴ * V‖ ≤ 1) : ‖V‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg V]

/-- Left multiplication by an operator on `AB` whose Gram matrix on `B` is a contraction does not increase
the Hilbert-Schmidt norm of a matrix on `BC`. -/
theorem hs_mul_onTail_le {M : Matrix (A × B) (A × B) ℂ} (hM : ‖matPtrace1 (Mᴴ * M)‖ ≤ 1)
    (Y : Matrix (B × C) (B × C) ℂ) : matHsNorm (M ⊗ₖ (1 : Matrix C C ℂ) * onTail Y) ≤ matHsNorm Y := by
  rw [← hs_fold, fold_mul, ← hs_foldR Y]
  refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
  exact mul_le_of_le_one_left (matHsNorm_nonneg _) (opNorm_le_one_of_gram (by rwa [foldL_gram]))

/-- The reduction of the vector `W` to the rows on `AB` and the columns on `A`. -/
theorem ent_fold {M : Matrix (A × B) (A × B) ℂ} {Y : Matrix (B × C) (B × C) ℂ}
    (h : M * ((1 : Matrix A A ℂ) ⊗ₖ matPtrace2 (Y * Yᴴ)) = M) :
    ent (fold (M ⊗ₖ (1 : Matrix C C ℂ) * onTail Y) * (fold (M ⊗ₖ (1 : Matrix C C ℂ) * onTail Y))ᴴ) =
      ent (matPtrace1 (Mᴴ * M)) := by
  rw [fold_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (foldR Y), foldR_gram,
    ← Matrix.mul_assoc, foldL_mul, h, ent_mul_conjTranspose, foldL_gram]

end Fold

section Chart
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} {A B C S : Finset ι}

/-- Coordinates of a region with three disjoint parts. -/
def chart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S) :
    (Part R A × Part R B) × Part R C ≃ Part R S :=
  ((join hAB rfl).prodCongr (Equiv.refl _)).trans (join hC hS)

theorem chart_apply_left (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ A) (h' : i ∈ S) :
    chart hAB hC hS p ⟨i, h'⟩ = p.1.1 ⟨i, h⟩ :=
  (join_apply_left hC hS _ _ (mem_union_left _ h) h').trans (join_apply_left hAB rfl _ _ h _)

theorem chart_apply_mid (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ B) (h' : i ∈ S) :
    chart hAB hC hS p ⟨i, h'⟩ = p.1.2 ⟨i, h⟩ :=
  (join_apply_left hC hS _ _ (mem_union_right _ h) h').trans (join_apply_right hAB rfl _ _ h _)

theorem chart_apply_right (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ C) (h' : i ∈ S) :
    chart hAB hC hS p ⟨i, h'⟩ = p.2 ⟨i, h⟩ :=
  join_apply_right hC hS _ _ h h'

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- An entry of `placeSub h X` vanishes unless its two configurations agree off `A`. -/
theorem placeSub_apply (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ) (w w' : Part R B) :
    placeSub h X w w' = if ∀ i : B, (i : ι) ∉ A → w i = w' i then X (restrict₂ h w) (restrict₂ h w')
      else 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective w
  obtain ⟨⟨x', y'⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective w'
  rw [placeSub, amp_apply, restrict₂_join_left, restrict₂_join_left]
  refine if_congr ⟨fun h1 i hi => ?_, fun h1 => funext fun i => ?_⟩ rfl rfl
  · have h2 : (i : ι) ∈ B \ A := mem_sdiff.mpr ⟨i.2, hi⟩
    exact (join_apply_right _ _ x y h2 i.2).trans
      ((congrFun h1 _).trans (join_apply_right _ _ x' y' h2 i.2).symm)
  · have h2 := mem_sdiff.mp i.2
    have h3 := h1 ⟨i, h2.1⟩ h2.2
    exact (join_apply_right _ _ x y i.2 h2.1).symm.trans
      (h3.trans (join_apply_right _ _ x' y' i.2 h2.1))

theorem placeSub_chart_left (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (h : A ∪ B ⊆ S) (X : Matrix (Part R (A ∪ B)) (Part R (A ∪ B)) ℂ) :
    (placeSub h X).submatrix (chart hAB hC hS) (chart hAB hC hS) =
      X.submatrix (join hAB rfl) (join hAB rfl) ⊗ₖ (1 : Matrix (Part R C) (Part R C) ℂ) := by
  ext p q
  rw [submatrix_apply, placeSub_apply, kroneckerMap_apply, submatrix_apply, one_apply, mul_ite, mul_one,
    mul_zero]
  have e : ∀ p : (Part R A × Part R B) × Part R C, restrict₂ h (chart hAB hC hS p) = join hAB rfl p.1 :=
    fun p => funext fun i => join_apply_left hC hS _ _ i.2 (h i.2)
  rw [e, e]
  refine if_congr ⟨fun h1 => funext fun i => ?_, fun h1 i hi => ?_⟩ rfl rfl
  · have h2 : (i : ι) ∈ S := hS ▸ mem_union_right _ i.2
    have h3 := h1 ⟨i, h2⟩ (disjoint_right.mp hC i.2)
    rwa [chart_apply_right _ _ _ _ i.2, chart_apply_right _ _ _ _ i.2] at h3
  · have h2 : (i : ι) ∈ C := (mem_union.mp (hS.symm ▸ i.2)).resolve_left hi
    rw [chart_apply_right _ _ _ _ h2, chart_apply_right _ _ _ _ h2, h1]

theorem placeSub_chart_mid (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (h : B ⊆ S) (X : Matrix (Part R B) (Part R B) ℂ) :
    (placeSub h X).submatrix (chart hAB hC hS) (chart hAB hC hS) =
      ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ X) ⊗ₖ (1 : Matrix (Part R C) (Part R C) ℂ) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [submatrix_apply, placeSub_apply, kroneckerMap_apply, kroneckerMap_apply, one_apply, one_apply]
  have e : ∀ p : (Part R A × Part R B) × Part R C, restrict₂ h (chart hAB hC hS p) = p.1.2 :=
    fun p => funext fun i => chart_apply_mid _ _ _ _ i.2 (h i.2)
  rw [e, e]
  have k : (∀ i : S, (i : ι) ∉ B → chart hAB hC hS ((a, b), c) i = chart hAB hC hS ((a', b'), c') i) ↔
      a = a' ∧ c = c' := by
    constructor
    · refine fun h1 => ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have h2 : (i : ι) ∈ S := hS ▸ mem_union_left _ (mem_union_left _ i.2)
        have h3 := h1 ⟨i, h2⟩ (disjoint_left.mp hAB i.2)
        rwa [chart_apply_left _ _ _ _ i.2, chart_apply_left _ _ _ _ i.2] at h3
      · have h2 : (i : ι) ∈ S := hS ▸ mem_union_right _ i.2
        have h3 := h1 ⟨i, h2⟩ fun h4 => disjoint_right.mp hC i.2 (mem_union_right _ h4)
        rwa [chart_apply_right _ _ _ _ i.2, chart_apply_right _ _ _ _ i.2] at h3
    · rintro ⟨rfl, rfl⟩ ⟨i, hi⟩ h1
      rcases mem_union.mp (hS.symm ▸ hi) with h2 | h2
      · have h3 := (mem_union.mp h2).resolve_right h1
        rw [chart_apply_left _ _ _ _ h3, chart_apply_left _ _ _ _ h3]
      · rw [chart_apply_right _ _ _ _ h2, chart_apply_right _ _ _ _ h2]
  rw [if_congr k rfl rfl]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2]

theorem placeSub_chart_tail (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (hBC : Disjoint B C) (h : B ∪ C ⊆ S) (X : Matrix (Part R (B ∪ C)) (Part R (B ∪ C)) ℂ) :
    (placeSub h X).submatrix (chart hAB hC hS) (chart hAB hC hS) =
      onTail (X.submatrix (join hBC rfl) (join hBC rfl)) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [submatrix_apply, placeSub_apply, onTail, submatrix_apply, kroneckerMap_apply, submatrix_apply,
    one_apply]
  have e : ∀ p : (Part R A × Part R B) × Part R C,
      restrict₂ h (chart hAB hC hS p) = join hBC rfl (p.1.2, p.2) := by
    intro p
    funext ⟨i, hi⟩
    change chart hAB hC hS p ⟨i, h hi⟩ = _
    rcases mem_union.mp hi with h1 | h1
    · rw [chart_apply_mid _ _ _ _ h1, join_apply_left _ _ _ _ h1]
    · rw [chart_apply_right _ _ _ _ h1, join_apply_right _ _ _ _ h1]
  rw [e, e]
  have k : (∀ i : S, (i : ι) ∉ B ∪ C →
      chart hAB hC hS ((a, b), c) i = chart hAB hC hS ((a', b'), c') i) ↔ a = a' := by
    constructor
    · refine fun h1 => funext fun i => ?_
      have h2 : (i : ι) ∈ S := hS ▸ mem_union_left _ (mem_union_left _ i.2)
      have h3 := h1 ⟨i, h2⟩ fun h4 => (mem_union.mp h4).elim (disjoint_left.mp hAB i.2)
        (disjoint_left.mp hC (mem_union_left _ i.2))
      rwa [chart_apply_left _ _ _ _ i.2, chart_apply_left _ _ _ _ i.2] at h3
    · rintro rfl ⟨i, hi⟩ h1
      rcases mem_union.mp (hS.symm ▸ hi) with h2 | h2
      · have h3 := (mem_union.mp h2).resolve_right fun h4 => h1 (mem_union_left _ h4)
        rw [chart_apply_left _ _ _ _ h3, chart_apply_left _ _ _ _ h3]
      · exact absurd (mem_union_right _ h2) h1
  rw [if_congr k rfl rfl]
  simp only [Equiv.prodAssoc_apply]
  split_ifs <;> simp

end Chart

section Support
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C X S : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

theorem trace_marg_mul_placeSub (h : B ⊆ X) (ρ : Matrix (Joint R) (Joint R) ℂ)
    (Y : Matrix (Part R B) (Part R B) ℂ) :
    (marg X ρ * placeSub h Y).trace = (marg B ρ * Y).trace := by
  rw [placeSub, ← trace_ptr_mul]
  exact congrArg (fun M => (M * Y).trace) (margSub_marg h ρ)

/-- The support of a reduction to `X` lies in the support of the reduction to a smaller region. -/
theorem rootOf_mul_placeSub_suppOf (hρ : ρ.PosSemidef) (h : B ⊆ X) :
    rootOf (marg X ρ) * placeSub h (suppOf (marg B ρ)) = rootOf (marg X ρ) := by
  set P := suppOf (marg B ρ) with hP
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP, suppOf_mul_self, sub_self,
      sub_zero]
  have h2 : (1 - P)ᴴ = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, (suppOf_isHermitian _).eq]
  have h3 : rootOf (marg X ρ) * placeSub h (1 - P) = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, ← placeSub_conjTranspose, h2,
      (rootOf_isHermitian _).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (rootOf _),
      rootOf_mul_self (marg_posSemidef X hρ), trace_mul_comm, Matrix.mul_assoc, ← map_mul, h1,
      trace_marg_mul_placeSub, Matrix.mul_sub, Matrix.mul_one, mul_suppOf (marg_posSemidef B hρ),
      sub_self, trace_zero]
  rw [map_sub, map_one, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h3
  exact h3.symm

theorem rootOn_mul_suppOf (hρ : ρ.PosSemidef) (h : B ⊆ X) :
    rootOn X ρ * place B (suppOf (marg B ρ)) = rootOn X ρ := by
  rw [rootOn, ← place_placeSub h, ← map_mul, rootOf_mul_placeSub_suppOf hρ h]

theorem invRootOn_mul_rootOn (S : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    invRootOn S ρ * rootOn S ρ = place S (suppOf (marg S ρ)) := by
  rw [invRootOn, rootOn, ← map_mul, invRootOf_mul_rootOf]

theorem place_univ_submatrix (A : Finset ι) (Y : Matrix (Part R A) (Part R A) ℂ) :
    (place A Y).submatrix univEquiv univEquiv = placeSub (subset_univ A) Y := by
  ext w w'
  rw [submatrix_apply, place_apply, placeSub_apply]
  exact if_congr ⟨fun h i => h i, fun h i => h ⟨i, mem_univ i⟩⟩ rfl rfl

theorem rootOn_univ (hρ : ρ.PosSemidef) : rootOn univ ρ = rootOf ρ := by
  have h : (rootOn univ ρ).submatrix univEquiv univEquiv = (rootOf ρ).submatrix univEquiv univEquiv := by
    rw [rootOn, place_univ_submatrix, marg_univ, rootOf_submatrix _ hρ]
    ext w w'
    rw [placeSub_apply, if_pos fun i hi => absurd (mem_univ _) hi]
    rfl
  ext w w'
  exact congrFun (congrFun h (univEquiv.symm w)) (univEquiv.symm w')

/-- Coordinates of all registers for a partition into three regions. -/
def fullChart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ) :
    (Part R A × Part R B) × Part R C ≃ Joint R := (chart hAB hC hS).trans univEquiv

theorem place_fullChart_left (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (Y : Matrix (Part R (A ∪ B)) (Part R (A ∪ B)) ℂ) :
    (place (A ∪ B) Y).submatrix (fullChart hAB hC hS) (fullChart hAB hC hS) =
      Y.submatrix (join hAB rfl) (join hAB rfl) ⊗ₖ (1 : Matrix (Part R C) (Part R C) ℂ) := by
  rw [← placeSub_chart_left hAB hC hS (subset_univ _), ← place_univ_submatrix]
  rfl

theorem place_fullChart_tail (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (hBC : Disjoint B C) (Y : Matrix (Part R (B ∪ C)) (Part R (B ∪ C)) ℂ) :
    (place (B ∪ C) Y).submatrix (fullChart hAB hC hS) (fullChart hAB hC hS) =
      onTail (Y.submatrix (join hBC rfl) (join hBC rfl)) := by
  rw [← placeSub_chart_tail hAB hC hS hBC (subset_univ _), ← place_univ_submatrix]
  rfl

omit [∀ i, DecidableEq (R i)] in
theorem marg_fullChart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (marg (A ∪ B) ρ).submatrix (join hAB rfl) (join hAB rfl) =
      matPtrace2 (ρ.submatrix (fullChart hAB hC hS) (fullChart hAB hC hS)) := by
  have h := ptr_join hC hS ρ
  rw [marg_univ] at h
  rw [← h]
  rfl

omit [Fintype ι] in
theorem placeSub_join_right (hAB : Disjoint A B) (h : B ⊆ A ∪ B)
    (Y : Matrix (Part R B) (Part R B) ℂ) :
    (placeSub h Y).submatrix (join hAB rfl) (join hAB rfl) = (1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [submatrix_apply, placeSub_apply, kroneckerMap_apply, one_apply]
  have e : ∀ p : Part R A × Part R B, restrict₂ h (join hAB rfl p) = p.2 :=
    fun p => restrict₂_join_right hAB rfl h p
  rw [e, e, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h1 => funext fun i => ?_, fun h1 i hi => ?_⟩ rfl rfl
  · have h2 := h1 ⟨i, mem_union_left _ i.2⟩ (disjoint_left.mp hAB i.2)
    rwa [join_apply_left _ _ _ _ i.2, join_apply_left _ _ _ _ i.2] at h2
  · have h2 := (mem_union.mp i.2).resolve_right hi
    rw [join_apply_left _ _ _ _ h2, join_apply_left _ _ _ _ h2]
    exact congrFun h1 _

end Support

theorem matPtrace2_onTail {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (Y : Matrix (B × C) (B × C) ℂ) :
    matPtrace2 (onTail Y : Matrix ((A × B) × C) ((A × B) × C) ℂ) = (1 : Matrix A A ℂ) ⊗ₖ matPtrace2 Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [matPtrace2, onTail, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, mul_sum]

section Pieces
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C X S : Finset ι} {ρ T : Matrix (Joint R) (Joint R) ℂ}

/-- Tracing out `C` from `1_A ⊗ ρ_{BC}`. -/
theorem marg_place_marg (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (hBC : Disjoint B C) (h : B ⊆ A ∪ B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg (A ∪ B) (place (B ∪ C) (marg (B ∪ C) ρ)) = placeSub h (marg B ρ) := by
  have h1 : (marg (A ∪ B) (place (B ∪ C) (marg (B ∪ C) ρ))).submatrix (join hAB rfl) (join hAB rfl) =
      (placeSub h (marg B ρ)).submatrix (join hAB rfl) (join hAB rfl) := by
    rw [marg_fullChart hAB hC hS, place_fullChart_tail hAB hC hS hBC, matPtrace2_onTail,
      matPtrace2_marg, placeSub_join_right]
  ext w w'
  have h2 := congrFun (congrFun h1 ((join hAB rfl).symm w)) ((join hAB rfl).symm w')
  simpa only [submatrix_apply, Equiv.apply_symm_apply] using h2

omit [∀ i, DecidableEq (R i)] in
/-- The Gram matrix on `B` of an operator on `A ∪ B`, in coordinates. -/
theorem gram_join (hAB : Disjoint A B) {M : Matrix (Part R (A ∪ B)) (Part R (A ∪ B)) ℂ}
    (hM : Mᴴ * M = marg (A ∪ B) T) :
    matPtrace1 ((M.submatrix (join hAB rfl) (join hAB rfl))ᴴ * M.submatrix (join hAB rfl) (join hAB rfl)) =
      marg B T := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hM, matPtrace1_marg]

/-- Left multiplication by `√ρ_{AB} ρ_B^{-1/2}` is a contraction on the operators on `B ∪ C`. This is
the isometry used in Eq. (149). -/
theorem hs_rootOn_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A B C : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : ρ.PosSemidef)
    (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ) (hBC : Disjoint B C)
    (N : Matrix (Part R (B ∪ C)) (Part R (B ∪ C)) ℂ) :
    matHsNorm (rootOn (A ∪ B) ρ * invRootOn B ρ * place (B ∪ C) N) ≤ matHsNorm N := by
  have hB : B ⊆ A ∪ B := subset_union_right
  set M := rootOf (marg (A ∪ B) ρ) * placeSub hB (invRootOf (marg B ρ)) with hM
  have h1 : rootOn (A ∪ B) ρ * invRootOn B ρ = place (A ∪ B) M := by
    rw [hM, map_mul, place_placeSub]
    rfl
  have h2 : Mᴴ * M = marg (A ∪ B) (invRootOn B ρ * ρ * invRootOn B ρ) := by
    rw [hM, conjTranspose_mul, ← placeSub_conjTranspose, (rootOf_isHermitian _).eq,
      (invRootOf_isHermitian _).eq, invRootOn, marg_place_mul_mul hB, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rootOf _), rootOf_mul_self (marg_posSemidef _ hρ)]
  rw [h1, ← ThermalSeparability.hs_reindex _ (fullChart hAB hC hS) (fullChart hAB hC hS),
    ← submatrix_mul_equiv _ _ _ (fullChart hAB hC hS), place_fullChart_left, place_fullChart_tail _ _ _ hBC,
    ← ThermalSeparability.hs_reindex N (join hBC rfl) (join hBC rfl)]
  refine hs_mul_onTail_le ?_ _
  rw [gram_join hAB h2, invRootOn, marg_mul_place, marg_place_mul, invRootOf_mul_mul (marg_posSemidef B hρ)]
  exact opNorm_suppOf_le _

end Pieces

section States
variable {n : Type} [Fintype n] [DecidableEq n]

theorem state_root (σ : Gibbs.State n) : σ.eval Real.sqrt = rootOf σ.mat := by
  rw [rootOf_eq σ.psd]
  exact JointAreaLaws.spectral_eval σ _

theorem state_invRoot (σ : Gibbs.State n) : JointAreaLaws.invRoot σ = invRootOf σ.mat := by
  rw [invRootOf_eq σ.psd, StripBounds.invRoot_eval]
  exact JointAreaLaws.spectral_eval σ _

theorem state_ent (σ : Gibbs.State n) : JointAreaLaws.S σ = ent σ.mat := by
  rw [JointAreaLaws.S_eq_vn, ent_eq σ.psd]

end States

section OneSite
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C S : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- Eq. (118) for the reduction of a density to three disjoint regions. -/
theorem hs_root_sub_le (hρ : IsDensity ρ) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hS : A ∪ B ∪ C = S) (h1 : A ∪ B ⊆ S) (h2 : B ⊆ S) (h3 : B ∪ C ⊆ S) :
    matHsNorm (rootOf (marg S ρ) - placeSub h1 (rootOf (marg (A ∪ B) ρ)) *
        placeSub h2 (invRootOf (marg B ρ)) * placeSub h3 (rootOf (marg (B ∪ C) ρ))) ≤
      11 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * cmi ρ A C B ^ (1 / 3 : ℝ) := by
  subst hS
  have hC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hd := (hρ.marg (A ∪ B ∪ C)).submatrix (chart hAB hC rfl)
  set τ := Gibbs.State.ofMatrix _ hd.psd hd.tr with hτ
  have eτ : τ.mat = (marg (A ∪ B ∪ C) ρ).submatrix (chart hAB hC rfl) (chart hAB hC rfl) :=
    Gibbs.State.ofMatrix_mat _ _ _
  have e1 : (JointAreaLaws.left τ).mat = (marg (A ∪ B) ρ).submatrix (join hAB rfl) (join hAB rfl) := by
    rw [JointAreaLaws.left_mat, eτ]
    exact matPtrace2_join₃ hAB hC ρ
  have e2 : (JointAreaLaws.right (JointAreaLaws.left τ)).mat = marg B ρ := by
    rw [JointAreaLaws.right_mat, e1, matPtrace1_marg]
  have e3 : (JointAreaLaws.right (ThermalSeparability.ungroup τ)).mat =
      (marg (B ∪ C) ρ).submatrix (join hBC rfl) (join hBC rfl) := by
    rw [JointAreaLaws.right_mat, ThermalSeparability.ungroup, Gibbs.State.relabel_mat, eτ]
    exact matPtrace1_join₃ hAB hC hBC ρ
  have e4 : ThermalSeparability.conditional τ = cmi ρ A C B := by
    rw [ThermalSeparability.conditional, state_ent, state_ent, state_ent, state_ent, e1, e2, e3, eτ,
      ent_submatrix, ent_submatrix, ent_submatrix]
    rfl
  have h := unrotated_product τ
  rw [state_root, state_root, state_root, state_invRoot, e1, e2, e3, e4, eτ,
    rootOf_submatrix _ (hρ.marg _).psd, rootOf_submatrix _ (hρ.marg _).psd,
    rootOf_submatrix _ (hρ.marg _).psd, log_card_part hρ] at h
  rw [← ThermalSeparability.hs_reindex _ (chart hAB hC rfl) (chart hAB hC rfl)]
  have e5 : (rootOf (marg (A ∪ B ∪ C) ρ) - placeSub h1 (rootOf (marg (A ∪ B) ρ)) *
        placeSub h2 (invRootOf (marg B ρ)) * placeSub h3 (rootOf (marg (B ∪ C) ρ))).submatrix
          (chart hAB hC rfl) (chart hAB hC rfl) =
      (rootOf (marg (A ∪ B ∪ C) ρ)).submatrix (chart hAB hC rfl) (chart hAB hC rfl) -
        ((rootOf (marg (A ∪ B) ρ)).submatrix (join hAB rfl) (join hAB rfl) ⊗ₖ
            (1 : Matrix (Part R C) (Part R C) ℂ)) *
          (((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ invRootOf (marg B ρ)) ⊗ₖ
            (1 : Matrix (Part R C) (Part R C) ℂ)) *
          onTail ((rootOf (marg (B ∪ C) ρ)).submatrix (join hBC rfl) (join hBC rfl)) := by
    rw [← placeSub_chart_left hAB hC rfl h1, ← placeSub_chart_mid hAB hC rfl h2,
      ← placeSub_chart_tail hAB hC rfl hBC h3, submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  rw [e5]
  refine h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
  have := sum_log_card_nonneg (R := R) A
  positivity

end OneSite

section Split
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {S : Finset ι}

omit [∀ i, DecidableEq (R i)] in
/-- The reduction of a pure state to `S`, in coordinates in which the configurations of `S` and those of
its complement are separate. -/
theorem marg_ket_of_split {P Q : Type*} [Fintype P] [Fintype Q] (e : P × Q ≃ Joint R)
    (h1 : ∀ p p' q q', (∀ i ∈ S, e (p, q) i = e (p', q') i) ↔ p = p')
    (h2 : ∀ p p' q q', (∀ i ∉ S, e (p, q) i = e (p', q') i) ↔ q = q') (w₀ : Joint R)
    (v : Joint R → ℂ) : ∃ f : P ≃ Part R S, (marg S (ket v)).submatrix f f =
      (of fun p q => v (e (p, q))) * (of fun p q => v (e (p, q)))ᴴ := by
  obtain ⟨⟨p₀, q₀⟩, -⟩ := e.surjective w₀
  let f : P → Part R S := fun p => S.restrict (e (p, q₀))
  let g : Q → Part R Sᶜ := fun q => Sᶜ.restrict (e (p₀, q))
  have hfg : ∀ p q, e (p, q) = glue S (f p, g q) := by
    intro p q
    funext i
    by_cases hi : i ∈ S
    · rw [glue_apply_mem _ _ hi]
      exact (h1 p p q q₀).mpr rfl i hi
    · rw [glue_apply_notMem _ _ hi]
      exact (h2 p p₀ q q).mpr rfl i hi
  have hf : f.Bijective := by
    refine ⟨fun p p' h => (h1 p p' q₀ q₀).mp fun i hi => congrFun h ⟨i, hi⟩, fun y => ?_⟩
    obtain ⟨⟨p, q⟩, hw⟩ := e.surjective (glue S (y, g q₀))
    refine ⟨p, funext fun i => ?_⟩
    have := (h1 p p q₀ q).mpr rfl i i.2
    rw [hw, glue_apply_mem _ _ i.2] at this
    exact this
  have hg : g.Bijective := by
    refine ⟨fun q q' h => (h2 p₀ p₀ q q').mp fun i hi => congrFun h ⟨i, mem_compl.mpr hi⟩, fun y => ?_⟩
    obtain ⟨⟨p, q⟩, hw⟩ := e.surjective (glue S (f p₀, y))
    refine ⟨q, funext fun i => ?_⟩
    have hi := mem_compl.mp i.2
    have := (h2 p₀ p q q).mpr rfl i hi
    rw [hw, glue_apply_notMem _ _ hi] at this
    exact this
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  ext p p'
  rw [submatrix_apply, marg_apply, ← (Equiv.ofBijective g hg).sum_comp, mul_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [conjTranspose_apply, of_apply, of_apply, ket, vecMulVec_apply, Pi.star_apply, hfg, hfg]
  rfl

end Split

section Doubling
variable {ι : Type*} {R : ι → Type*}

/-- Configurations of the registers and their copies, as pairs of configurations. -/
def doubled : Joint R × Joint R ≃ Joint (Doubled R) where
  toFun p i := bif i.2 then p.2 i.1 else p.1 i.1
  invFun w := (fun i => w (i, false), fun i => w (i, true))
  left_inv _ := rfl
  right_inv w := by funext ⟨i, b⟩; cases b <;> rfl

theorem vecJoint_doubled (M : Matrix (Joint R) (Joint R) ℂ) (x y : Joint R) :
    vecJoint M (doubled (x, y)) = M x y := rfl

theorem vecJoint_sub (M N : Matrix (Joint R) (Joint R) ℂ) :
    vecJoint (M - N) = vecJoint M - vecJoint N := rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)]

omit [DecidableEq ι] in
/-- The norm of `vec M` is the Hilbert-Schmidt norm of `M`. -/
theorem vnorm_vecJoint [DecidableEq ι] (M : Matrix (Joint R) (Joint R) ℂ) :
    vnorm (vecJoint M) = matHsNorm M := by
  rw [← sq_eq_sq₀ (vnorm_nonneg _) (matHsNorm_nonneg _), vnorm_sq, matHsNorm_sq, matHsNormSq_eq_sum,
    ← doubled.sum_comp, Fintype.sum_prod_type]
  rfl

variable [∀ i, DecidableEq (R i)] {A B C : Finset ι}

/-- Coordinates of the registers and their copies for a partition into three regions. The first factor has
the registers in `A` and `B` and the copies of `A`. -/
def doubledChart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ) :
    ((Part R A × Part R B) × Part R A) × ((Part R C × Part R B) × Part R C) ≃ Joint (Doubled R) :=
  (Equiv.trans
    { toFun := fun p => ((p.1.1, p.2.1.1), ((p.1.2, p.2.1.2), p.2.2))
      invFun := fun p => ((p.1.1, p.2.1.1), ((p.1.2, p.2.1.2), p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    ((fullChart hAB hC hS).prodCongr (fullChart hAB hC hS))).trans doubled

end Doubling

section Marginal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C X S : Finset ι} {ρ T : Matrix (Joint R) (Joint R) ℂ}

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem fullChart_apply_left (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ A) :
    fullChart hAB hC hS p i = p.1.1 ⟨i, h⟩ := chart_apply_left hAB hC hS p h (mem_univ i)

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem fullChart_apply_mid (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ B) :
    fullChart hAB hC hS p i = p.1.2 ⟨i, h⟩ := chart_apply_mid hAB hC hS p h (mem_univ i)

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem fullChart_apply_right (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (p : (Part R A × Part R B) × Part R C) {i : ι} (h : i ∈ C) :
    fullChart hAB hC hS p i = p.2 ⟨i, h⟩ := chart_apply_right hAB hC hS p h (mem_univ i)

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
/-- The first factor of `doubledChart` consists of the registers in `both A ∪ orig B`. -/
theorem doubledChart_left_iff (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (p p' : (Part R A × Part R B) × Part R A) (q q' : (Part R C × Part R B) × Part R C) :
    (∀ i ∈ both A ∪ orig B, doubledChart hAB hC hS (p, q) i = doubledChart hAB hC hS (p', q') i) ↔
      p = p' := by
  obtain ⟨⟨a, b⟩, a'⟩ := p
  obtain ⟨⟨x, y⟩, x'⟩ := p'
  obtain ⟨⟨c, d⟩, c'⟩ := q
  obtain ⟨⟨z, u⟩, z'⟩ := q'
  have e0 : ∀ i, doubledChart hAB hC hS (((a, b), a'), ((c, d), c')) (i, false) =
      fullChart hAB hC hS ((a, b), c) i := fun _ => rfl
  have e1 : ∀ i, doubledChart hAB hC hS (((a, b), a'), ((c, d), c')) (i, true) =
      fullChart hAB hC hS ((a', d), c') i := fun _ => rfl
  have f0 : ∀ i, doubledChart hAB hC hS (((x, y), x'), ((z, u), z')) (i, false) =
      fullChart hAB hC hS ((x, y), z) i := fun _ => rfl
  have f1 : ∀ i, doubledChart hAB hC hS (((x, y), x'), ((z, u), z')) (i, true) =
      fullChart hAB hC hS ((x', u), z') i := fun _ => rfl
  constructor
  · intro h
    have h1 : a = x := funext fun i => by
      have := h (i, false) (by simp)
      rwa [e0, f0, fullChart_apply_left _ _ _ _ i.2, fullChart_apply_left _ _ _ _ i.2] at this
    have h2 : b = y := funext fun i => by
      have := h (i, false) (by simp)
      rwa [e0, f0, fullChart_apply_mid _ _ _ _ i.2, fullChart_apply_mid _ _ _ _ i.2] at this
    have h3 : a' = x' := funext fun i => by
      have := h (i, true) (by simp)
      rwa [e1, f1, fullChart_apply_left _ _ _ _ i.2, fullChart_apply_left _ _ _ _ i.2] at this
    rw [h1, h2, h3]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rintro ⟨i, s⟩ hi
    rw [mem_union, mem_both, mem_orig] at hi
    rcases hi with hi | ⟨hi, hs⟩
    · have hi : i ∈ A := hi
      cases s
      · rw [e0, f0, fullChart_apply_left _ _ _ _ hi, fullChart_apply_left _ _ _ _ hi]
      · rw [e1, f1, fullChart_apply_left _ _ _ _ hi, fullChart_apply_left _ _ _ _ hi]
    · have hi : i ∈ B := hi
      have hs : s = false := hs
      subst hs
      rw [e0, f0, fullChart_apply_mid _ _ _ _ hi, fullChart_apply_mid _ _ _ _ hi]

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
/-- The second factor of `doubledChart` consists of the other registers. -/
theorem doubledChart_right_iff (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (p p' : (Part R A × Part R B) × Part R A) (q q' : (Part R C × Part R B) × Part R C) :
    (∀ i ∉ both A ∪ orig B, doubledChart hAB hC hS (p, q) i = doubledChart hAB hC hS (p', q') i) ↔
      q = q' := by
  obtain ⟨⟨a, b⟩, a'⟩ := p
  obtain ⟨⟨x, y⟩, x'⟩ := p'
  obtain ⟨⟨c, d⟩, c'⟩ := q
  obtain ⟨⟨z, u⟩, z'⟩ := q'
  have e0 : ∀ i, doubledChart hAB hC hS (((a, b), a'), ((c, d), c')) (i, false) =
      fullChart hAB hC hS ((a, b), c) i := fun _ => rfl
  have e1 : ∀ i, doubledChart hAB hC hS (((a, b), a'), ((c, d), c')) (i, true) =
      fullChart hAB hC hS ((a', d), c') i := fun _ => rfl
  have f0 : ∀ i, doubledChart hAB hC hS (((x, y), x'), ((z, u), z')) (i, false) =
      fullChart hAB hC hS ((x, y), z) i := fun _ => rfl
  have f1 : ∀ i, doubledChart hAB hC hS (((x, y), x'), ((z, u), z')) (i, true) =
      fullChart hAB hC hS ((x', u), z') i := fun _ => rfl
  have k1 : ∀ i ∈ C, i ∉ A := fun i h1 h2 => disjoint_right.mp hC h1 (mem_union_left _ h2)
  have k2 : ∀ i ∈ C, i ∉ B := fun i h1 h2 => disjoint_right.mp hC h1 (mem_union_right _ h2)
  have k3 : ∀ i ∈ B, i ∉ A := fun i h1 h2 => disjoint_right.mp hAB h1 h2
  constructor
  · intro h
    have h1 : c = z := funext fun i => by
      have := h (i, false) (by simp [k1 i i.2, k2 i i.2])
      rwa [e0, f0, fullChart_apply_right _ _ _ _ i.2, fullChart_apply_right _ _ _ _ i.2] at this
    have h2 : d = u := funext fun i => by
      have := h (i, true) (by simp [k3 i i.2])
      rwa [e1, f1, fullChart_apply_mid _ _ _ _ i.2, fullChart_apply_mid _ _ _ _ i.2] at this
    have h3 : c' = z' := funext fun i => by
      have := h (i, true) (by simp [k1 i i.2])
      rwa [e1, f1, fullChart_apply_right _ _ _ _ i.2, fullChart_apply_right _ _ _ _ i.2] at this
    rw [h1, h2, h3]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rintro ⟨i, s⟩ hi
    rw [mem_union, mem_both, mem_orig, not_or] at hi
    have hA : i ∉ A := hi.1
    rcases mem_union.mp (hS.symm ▸ mem_univ i) with h1 | h1
    · have hB := (mem_union.mp h1).resolve_left hA
      cases s
      · exact absurd ⟨hB, rfl⟩ hi.2
      · rw [e1, f1, fullChart_apply_mid _ _ _ _ hB, fullChart_apply_mid _ _ _ _ hB]
    · cases s
      · rw [e0, f0, fullChart_apply_right _ _ _ _ h1, fullChart_apply_right _ _ _ _ h1]
      · rw [e1, f1, fullChart_apply_right _ _ _ _ h1, fullChart_apply_right _ _ _ _ h1]

/-- A vector `vec (M Y)` with `M` on `A ∪ B` and `Y` on `B ∪ C`, where tracing `C` out of `Y Yᴴ` gives an
operator that `M` absorbs. Its reduction to the registers in `A ∪ B` and the copies of `A` does not depend
on `Y`, and has the entropy of `T_B` if `Mᴴ M = T_{AB}`. -/
theorem H_vecJoint_mul (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = univ)
    (hBC : Disjoint B C) (w₀ : Joint R) {M : Matrix (Part R (A ∪ B)) (Part R (A ∪ B)) ℂ}
    {Y : Matrix (Part R (B ∪ C)) (Part R (B ∪ C)) ℂ} (hM : Mᴴ * M = marg (A ∪ B) T)
    (h : M * marg (A ∪ B) (place (B ∪ C) (Y * Yᴴ)) = M) :
    H (ket (vecJoint (place (A ∪ B) M * place (B ∪ C) Y))) (both A ∪ orig B) = H T B ∧
      (ket (vecJoint (place (A ∪ B) M * place (B ∪ C) Y))).trace = T.trace := by
  set M' := M.submatrix (join hAB rfl) (join hAB rfl)
  set Y' := Y.submatrix (join hBC rfl) (join hBC rfl)
  have e1 : (place (A ∪ B) M * place (B ∪ C) Y).submatrix (fullChart hAB hC hS) (fullChart hAB hC hS) =
      (M' ⊗ₖ (1 : Matrix (Part R C) (Part R C) ℂ)) * onTail Y' := by
    rw [← submatrix_mul_equiv _ _ _ (fullChart hAB hC hS), place_fullChart_left,
      place_fullChart_tail _ _ _ hBC]
  have h' : M' * ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ matPtrace2 (Y' * Y'ᴴ)) = M' := by
    have h1 := congrArg (fun Z => Z.submatrix (join hAB rfl) (join hAB rfl)) h
    dsimp only at h1
    rw [← submatrix_mul_equiv _ _ _ (join hAB rfl), marg_fullChart hAB hC hS,
      place_fullChart_tail _ _ _ hBC, matPtrace2_onTail, ← submatrix_mul_equiv _ _ _ (join hBC rfl),
      ← conjTranspose_submatrix] at h1
    exact h1
  obtain ⟨f, hf⟩ := marg_ket_of_split (doubledChart hAB hC hS) (doubledChart_left_iff hAB hC hS)
    (doubledChart_right_iff hAB hC hS) (doubled (w₀, w₀))
    (vecJoint (place (A ∪ B) M * place (B ∪ C) Y))
  have e2 : (of fun p q => vecJoint (place (A ∪ B) M * place (B ∪ C) Y) (doubledChart hAB hC hS (p, q))) =
      fold ((M' ⊗ₖ (1 : Matrix (Part R C) (Part R C) ℂ)) * onTail Y') := by
    rw [← e1]
    rfl
  rw [e2] at hf
  have h2 := ent_fold h'
  rw [gram_join hAB hM] at h2
  constructor
  · rw [H, ← ent_submatrix f, hf, h2, H]
  · rw [← trace_marg (both A ∪ orig B), ← trace_marg B T, ← gram_join hAB hM, ← foldL_gram,
      trace_mul_comm (foldL M')ᴴ]
    have h3 : ((marg (both A ∪ orig B) (ket (vecJoint (place (A ∪ B) M *
        place (B ∪ C) Y)))).submatrix f f).trace =
        (marg (both A ∪ orig B) (ket (vecJoint (place (A ∪ B) M * place (B ∪ C) Y)))).trace :=
      f.sum_comp fun i => marg (both A ∪ orig B) (ket (vecJoint (place (A ∪ B) M * place (B ∪ C) Y))) i i
    rw [← h3, hf, fold_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (foldR Y'),
      foldR_gram, ← Matrix.mul_assoc, foldL_mul, h']

/-- Tracing out `C` from `1 ⊗ ρ_{BC}`, for a region `X` that contains `B`. -/
theorem marg_place_marg_of_subset (hXC : Disjoint X C) (hU : X ∪ C = univ) (h : B ⊆ X)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg X (place (B ∪ C) (marg (B ∪ C) ρ)) = placeSub h (marg B ρ) := by
  have e : X \ B ∪ B = X := sdiff_union_of_subset h
  have key : ∀ (Z : Finset ι) (_ : X \ B ∪ B = Z) (h' : B ⊆ Z),
      marg Z (place (B ∪ C) (marg (B ∪ C) ρ)) = placeSub h' (marg B ρ) := by
    intro Z hZ h'
    subst hZ
    exact marg_place_marg sdiff_disjoint (by rwa [e]) (by rwa [e]) (hXC.mono_left h) h' ρ
  exact key X e h

end Marginal

section Traces
variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq m] [DecidableEq n]

theorem hs_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    matHsNorm A ^ 2 = (Aᴴ * A).trace.re := by rw [matHsNorm_sq]; rfl

omit [DecidableEq n] in
/-- `‖∑ (A_a A_aᴴ - B_a B_aᴴ)‖₁ ≤ 2 (∑ ‖A_a - B_a‖₂²)^{1/2}` for two families of total weight one. -/
theorem trNorm_sum_gram_sub_le {A B : κ → Matrix m n ℂ} (hA : ∑ a, matHsNorm (A a) ^ 2 = 1)
    (hB : ∑ a, matHsNorm (B a) ^ 2 = 1) :
    trNorm (∑ a, A a * (A a)ᴴ - ∑ a, B a * (B a)ᴴ) ≤ 2 * √(∑ a, matHsNorm (A a - B a) ^ 2) := by
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  have e : (U * (∑ a, A a * (A a)ᴴ - ∑ a, B a * (B a)ᴴ)).trace =
      ∑ a, (((A a)ᴴ * (U * (A a - B a))).trace + ((A a - B a)ᴴ * (U * B a)).trace) := by
    rw [← sum_sub_distrib, mul_sum, trace_sum]
    refine sum_congr rfl fun a _ => ?_
    have h1 : ((A a)ᴴ * (U * (A a - B a))).trace = (U * ((A a - B a) * (A a)ᴴ)).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    have h2 : ((A a - B a)ᴴ * (U * B a)).trace = (U * (B a * (A a - B a)ᴴ)).trace := by
      rw [trace_mul_comm, Matrix.mul_assoc]
    rw [h1, h2, ← trace_add, ← Matrix.mul_add]
    congr 2
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  have h1 : ∀ a, ‖((A a)ᴴ * (U * (A a - B a))).trace + ((A a - B a)ᴴ * (U * B a)).trace‖ ≤
      (matHsNorm (A a) + matHsNorm (B a)) * matHsNorm (A a - B a) := by
    intro a
    have h2 := norm_trace_mul_le_hsNorm (A a)ᴴ (U * (A a - B a))
    have h3 := norm_trace_mul_le_hsNorm (A a - B a)ᴴ (U * B a)
    rw [matHsNorm_conjTranspose, matHsNorm_mul_unitary_left hU] at h2 h3
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, mul_comm (matHsNorm (B a))]
    exact add_le_add h2 h3
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => h1 a).trans ?_)
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun a => matHsNorm (A a) + matHsNorm (B a))
    fun a => matHsNorm (A a - B a)
  have h3 : ∑ a, (matHsNorm (A a) + matHsNorm (B a)) ^ 2 ≤ 4 := by
    have h4 : ∀ a, (matHsNorm (A a) + matHsNorm (B a)) ^ 2 ≤
        2 * matHsNorm (A a) ^ 2 + 2 * matHsNorm (B a) ^ 2 := fun a => by
      nlinarith [sq_nonneg (matHsNorm (A a) - matHsNorm (B a))]
    refine (sum_le_sum fun a _ => h4 a).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hA, hB]
    norm_num
  set s := ∑ a, matHsNorm (A a - B a) ^ 2
  have hs : 0 ≤ s := sum_nonneg fun a _ => sq_nonneg _
  refine Real.le_sqrt_of_sq_le ?_ |>.trans (le_of_eq ?_) (b := √(4 * s))
  · exact h2.trans (mul_le_mul_of_nonneg_right h3 hs)
  · rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Traces

/-- Tracing out a reference commutes with operators on the first system. -/
theorem matPtrace2_kron_conj {P X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (V : Matrix P X ℂ) (M : Matrix (X × Y) (X × Y) ℂ) :
    matPtrace2 ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) = V * matPtrace2 M * Vᴴ := by
  ext p q
  have e : ∀ u v, ∑ y, V p u * M (u, y) (v, y) * star (V q v) = V p u * matPtrace2 M u v * star (V q v) :=
    fun u v => by rw [matPtrace2, mul_sum, sum_mul]
  rw [mul_apply, matPtrace2]
  simp only [Registers.kron_conj_apply]
  rw [sum_comm, sum_congr rfl fun u _ => sum_comm]
  simp only [e, mul_apply, sum_mul, conjTranspose_apply]
  exact sum_comm

/-- Partial sums of a sequence that is bounded by `d₁` for the first `p` terms and by `d₂` later. -/
theorem sum_Ico_le_two {a : ℕ → ℝ} {n p : ℕ} {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h1 : ∀ k < n, a k ≤ d₁) (h2 : ∀ k < n, p ≤ k → a k ≤ d₂) (j : ℕ) :
    ∑ k ∈ Ico j n, a k ≤ (if j < p then p * d₁ else 0) + n * d₂ := by
  have h3 : ∀ k ∈ Ico j n, a k ≤ (if k < p then d₁ else 0) + d₂ := by
    intro k hk
    have hk' := (mem_Ico.mp hk).2
    split_ifs with h
    · linarith [h1 k hk']
    · linarith [h2 k hk' (not_lt.mp h)]
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ico]
  have h4 : ((n - j : ℕ) : ℝ) * d₂ ≤ n * d₂ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n j)) hd₂
  refine add_le_add ?_ h4
  split_ifs with h
  · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hd₁
    calc _ ≤ (range p).card := card_le_card fun k hk => mem_range.mpr (mem_filter.mp hk).2
      _ = p := card_range p
  · have h5 : (Ico j n).filter (· < p) = ∅ := filter_eq_empty_iff.mpr fun k hk h6 =>
      h (lt_of_le_of_lt (mem_Ico.mp hk).1 h6)
    rw [h5, card_empty, Nat.cast_zero, zero_mul]

end PairedInformation

/-! ### Moving the sites of an end into the buffer -/

namespace Reg
open Registers PairedInformation

section Lists
variable {ι : Type*} [DecidableEq ι] {l : List ι} {A B C : Finset ι} {j : ℕ}

/-- The sites that are still at the end before step `j`, the set `A_j` of Eq. (147). Steps are counted
from zero. -/
def endAt (l : List ι) (j : ℕ) : Finset ι := (l.drop j).toFinset

/-- The buffer before step `j`, the set `B_j` of Eq. (147). The first `j` sites of the list have been moved
into it. -/
def bufferAt (B : Finset ι) (l : List ι) (j : ℕ) : Finset ι := B ∪ (l.take j).toFinset

@[simp] theorem endAt_zero (l : List ι) : endAt l 0 = l.toFinset := rfl

@[simp] theorem endAt_length (l : List ι) : endAt l l.length = ∅ := by simp [endAt]

@[simp] theorem bufferAt_zero (B : Finset ι) (l : List ι) : bufferAt B l 0 = B := by simp [bufferAt]

@[simp] theorem bufferAt_length (B : Finset ι) (l : List ι) : bufferAt B l l.length = B ∪ l.toFinset := by
  simp [bufferAt]

theorem endAt_eq (h : j < l.length) : endAt l j = {l[j]} ∪ endAt l (j + 1) := by
  rw [endAt, endAt, List.drop_eq_getElem_cons h, List.toFinset_cons, insert_eq]

theorem bufferAt_succ (h : j < l.length) (B : Finset ι) : bufferAt B l (j + 1) = {l[j]} ∪ bufferAt B l j := by
  rw [bufferAt, bufferAt, List.take_succ_eq_append_getElem h, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, ← union_assoc, union_comm]

theorem endAt_union_bufferAt (l : List ι) (B : Finset ι) (j : ℕ) :
    endAt l j ∪ bufferAt B l j = l.toFinset ∪ B := by
  have h : (l.take j).toFinset ∪ (l.drop j).toFinset = l.toFinset := by
    rw [← List.toFinset_append, List.take_append_drop]
  rw [← h, endAt, bufferAt, union_comm B, ← union_assoc, union_comm (l.drop j).toFinset]

theorem endAt_subset (l : List ι) (j : ℕ) : endAt l j ⊆ l.toFinset := fun i hi => by
  rw [endAt, List.mem_toFinset] at hi
  exact List.mem_toFinset.mpr (List.mem_of_mem_drop hi)

theorem bufferAt_subset (B : Finset ι) (l : List ι) (j : ℕ) : bufferAt B l j ⊆ B ∪ l.toFinset :=
  union_subset_union_right fun i hi => by
    rw [List.mem_toFinset] at hi ⊢
    exact List.mem_of_mem_take hi

theorem subset_bufferAt (B : Finset ι) (l : List ι) (j : ℕ) : B ⊆ bufferAt B l j := subset_union_left

theorem disjoint_endAt_bufferAt (hl : l.Nodup) (hB : Disjoint l.toFinset B) (j : ℕ) :
    Disjoint (endAt l j) (bufferAt B l j) := by
  refine disjoint_union_right.mpr ⟨hB.mono_left (endAt_subset l j), ?_⟩
  rw [endAt, List.disjoint_toFinset_iff_disjoint]
  exact (List.disjoint_take_drop hl le_rfl).symm

theorem disjoint_bufferAt (hAC : Disjoint l.toFinset C) (hBC : Disjoint B C) (j : ℕ) :
    Disjoint (bufferAt B l j) C :=
  (disjoint_union_left.mpr ⟨hBC, hAC⟩).mono_left (bufferAt_subset B l j)

theorem getElem_notMem_endAt (hl : l.Nodup) (h : j < l.length) : l[j] ∉ endAt l (j + 1) := by
  have h1 := hl.sublist (List.drop_sublist j l)
  rw [List.drop_eq_getElem_cons h, List.nodup_cons] at h1
  rw [endAt, List.mem_toFinset]
  exact h1.1

theorem getElem_mem_endAt (h : j < l.length) : l[j] ∈ endAt l j := by
  rw [endAt_eq h]
  exact mem_union_left _ (mem_singleton_self _)

end Lists

section Interpolation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C X : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- The product `√ρ_X ρ_B^{-1/2} √ρ_{BC}` of Eq. (148), with the inverse square root on the support and
all factors extended by identities. -/
def interpolant (ρ : Matrix (Joint R) (Joint R) ℂ) (X C B : Finset ι) : Matrix (Joint R) (Joint R) ℂ :=
  rootOn X ρ * invRootOn B ρ * rootOn (B ∪ C) ρ

/-- The last matrix of the interpolation (148) is `√ρ`. -/
theorem interpolant_self (hρ : ρ.PosSemidef) (h : X ∪ C = univ) : interpolant ρ X C X = rootOf ρ := by
  have h1 : rootOn X ρ * invRootOn X ρ = place X (suppOf (marg X ρ)) := by
    rw [rootOn, invRootOn, ← map_mul, ← suppOf]
  have h2 := congrArg conjTranspose (rootOn_mul_suppOf hρ (subset_univ X))
  rw [conjTranspose_mul, (rootOn_isHermitian _ _).eq, ← place_conjTranspose,
    (suppOf_isHermitian _).eq] at h2
  rw [interpolant, h1, h, h2, rootOn_univ hρ]

/-- One step of the interpolation, Eqs. (149) and (150): the site `a` moves from the end into the buffer.
The remaining sites `A` of this end have been discarded by data processing. -/
theorem hs_interpolant_sub_le (hρ : IsDensity ρ) {a : ι} (haA : a ∉ A) (haB : a ∉ B) (haC : a ∉ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : {a} ∪ A ∪ B ∪ C = univ) :
    matHsNorm (interpolant ρ ({a} ∪ A ∪ B) C ({a} ∪ B) - interpolant ρ ({a} ∪ A ∪ B) C B) ≤
      11 * (1 + Real.log (Fintype.card (R a))) * cmi ρ ({a} ∪ A) C B ^ (1 / 3 : ℝ) := by
  have haB' : Disjoint {a} B := disjoint_singleton_left.mpr haB
  have haC' : Disjoint {a} C := disjoint_singleton_left.mpr haC
  have hX : A ∪ ({a} ∪ B) = {a} ∪ A ∪ B := by rw [union_left_comm, union_assoc]
  have hd1 : Disjoint A ({a} ∪ B) := disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr haA, hAB⟩
  have hd2 : Disjoint ({a} ∪ B) C := disjoint_union_left.mpr ⟨haC', hBC⟩
  have hd3 : Disjoint (A ∪ ({a} ∪ B)) C := disjoint_union_left.mpr ⟨hAC, hd2⟩
  have k1 : {a} ∪ B ⊆ {a} ∪ B ∪ C := subset_union_left
  have k2 : B ⊆ {a} ∪ B ∪ C := subset_union_right.trans subset_union_left
  have k3 : B ∪ C ⊆ {a} ∪ B ∪ C := by rw [union_assoc]; exact subset_union_right
  set E := rootOf (marg ({a} ∪ B ∪ C) ρ) - placeSub k1 (rootOf (marg ({a} ∪ B) ρ)) *
    placeSub k2 (invRootOf (marg B ρ)) * placeSub k3 (rootOf (marg (B ∪ C) ρ)) with hE
  have e : interpolant ρ ({a} ∪ A ∪ B) C ({a} ∪ B) - interpolant ρ ({a} ∪ A ∪ B) C B =
      rootOn (A ∪ ({a} ∪ B)) ρ * invRootOn ({a} ∪ B) ρ * place ({a} ∪ B ∪ C) E := by
    have h1 : place ({a} ∪ B ∪ C) E =
        rootOn ({a} ∪ B ∪ C) ρ - rootOn ({a} ∪ B) ρ * invRootOn B ρ * rootOn (B ∪ C) ρ := by
      rw [hE, map_sub, map_mul, map_mul, place_placeSub, place_placeSub, place_placeSub]
      rfl
    have h2 : rootOn (A ∪ ({a} ∪ B)) ρ * invRootOn ({a} ∪ B) ρ * rootOn ({a} ∪ B) ρ =
        rootOn (A ∪ ({a} ∪ B)) ρ := by
      rw [Matrix.mul_assoc, invRootOn_mul_rootOn, rootOn_mul_suppOf hρ.psd subset_union_right]
    rw [h1, Matrix.mul_sub, ← Matrix.mul_assoc _ (_ * _), ← Matrix.mul_assoc _ (rootOn _ _), h2, hX]
    rfl
  rw [e]
  refine (hs_rootOn_mul_le hρ.psd hd1 hd3 (by rw [hX, hU]) hd2 E).trans ?_
  refine (hs_root_sub_le hρ haB' haC' hBC rfl k1 k2 k3).trans ?_
  rw [sum_singleton]
  have h3 : cmi ρ {a} C B ≤ cmi ρ ({a} ∪ A) C B :=
    cmi_mono_left hρ (disjoint_union_left.mpr ⟨haC', hAC⟩) subset_union_left B
  have h4 := log_card_nonneg (R := R) a
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cmi_nonneg hρ haC' B) h3 (by norm_num))
    (by positivity)

/-- The interpolation (147) and (148) along a list of the sites of `A`: the distance of `√ρ` from the
matrix before step `j`. -/
theorem hs_rootOf_sub_interpolant_le (hρ : IsDensity ρ) {l : List ι} (hl : l.Nodup)
    (hAB : Disjoint l.toFinset B) (hAC : Disjoint l.toFinset C) (hBC : Disjoint B C)
    (hU : l.toFinset ∪ B ∪ C = univ) {D : ℝ} (hD : ∀ i ∈ l, 1 + Real.log (Fintype.card (R i)) ≤ D)
    {j : ℕ} (hj : j ≤ l.length) :
    matHsNorm (rootOf ρ - interpolant ρ (l.toFinset ∪ B) C (bufferAt B l j)) ≤
      ∑ k ∈ Ico j l.length, 11 * D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ) := by
  have key : ∀ m, j ≤ m → m ≤ l.length → matHsNorm (interpolant ρ (l.toFinset ∪ B) C (bufferAt B l m) -
      interpolant ρ (l.toFinset ∪ B) C (bufferAt B l j)) ≤
      ∑ k ∈ Ico j m, 11 * D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self, Ico_self, sum_empty, ThermalSeparability.Analysis.hzero]
    | succ m hm ih =>
      intro h
      have hm' : m < l.length := h
      rw [sum_Ico_succ_top hm]
      have ha : l[m] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem hm')
      have hdB := disjoint_endAt_bufferAt hl hAB m
      have hdC := disjoint_bufferAt (B := B) hAC hBC m
      have hX : {l[m]} ∪ endAt l (m + 1) ∪ bufferAt B l m = l.toFinset ∪ B := by
        rw [← endAt_eq hm', endAt_union_bufferAt]
      have h1 := hs_interpolant_sub_le (A := endAt l (m + 1)) (B := bufferAt B l m) (C := C) hρ
        (getElem_notMem_endAt hl hm') (disjoint_left.mp hdB (getElem_mem_endAt hm'))
        (disjoint_left.mp hAC ha)
        (hdB.mono_left (by rw [endAt_eq hm']; exact subset_union_right))
        (hAC.mono_left (endAt_subset _ _)) hdC (by rw [hX, hU])
      rw [hX, ← endAt_eq hm', ← bufferAt_succ hm'] at h1
      have h2 : 11 * (1 + Real.log (Fintype.card (R l[m]))) *
          cmi ρ (endAt l m) C (bufferAt B l m) ^ (1 / 3 : ℝ) ≤
          11 * D * cmi ρ (endAt l m) C (bufferAt B l m) ^ (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
          (cmi_nonneg hρ (hAC.mono_left (endAt_subset _ _)) _) _)
        linarith [hD _ (List.getElem_mem hm')]
      have h3 := ThermalSeparability.Analysis.hs_add
        (interpolant ρ (l.toFinset ∪ B) C (bufferAt B l (m + 1)) -
          interpolant ρ (l.toFinset ∪ B) C (bufferAt B l m))
        (interpolant ρ (l.toFinset ∪ B) C (bufferAt B l m) -
          interpolant ρ (l.toFinset ∪ B) C (bufferAt B l j))
      rw [sub_add_sub_cancel] at h3
      linarith [ih (Nat.le_of_succ_le h)]
  have h := key l.length hj le_rfl
  rwa [bufferAt_length, union_comm B, interpolant_self hρ.psd hU] at h

end Interpolation

section Interpolants
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B B₀ C X : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- The vector of the matrix (148) with buffer `B₀`. For every larger buffer `B` its reduction to the
registers in `A ∪ B` and the copies of `A` is that of the canonical vector of `ρ_{AB}`, and has the entropy
of `ρ_B`. This is the statement above Eq. (151). -/
theorem H_interpolant (hρ : IsDensity ρ) (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C)
    (hS : A ∪ B ∪ C = univ) (h₀ : B₀ ⊆ B) :
    H (ket (vecJoint (interpolant ρ (A ∪ B) C B₀))) (both A ∪ orig B) = H ρ B ∧
      (ket (vecJoint (interpolant ρ (A ∪ B) C B₀))).trace = 1 := by
  have hBC : Disjoint B C := hC.mono_left subset_union_right
  have k0 : B₀ ⊆ A ∪ B := h₀.trans subset_union_right
  have k1 : B₀ ⊆ B ∪ C := h₀.trans subset_union_left
  have k2 : B₀ ∪ C ⊆ B ∪ C := union_subset_union_left h₀
  set M := rootOf (marg (A ∪ B) ρ) with hM
  set Y := placeSub k1 (invRootOf (marg B₀ ρ)) * placeSub k2 (rootOf (marg (B₀ ∪ C) ρ)) with hY
  have e1 : interpolant ρ (A ∪ B) C B₀ = place (A ∪ B) M * place (B ∪ C) Y := by
    rw [hY, map_mul, place_placeSub, place_placeSub, ← Matrix.mul_assoc]
    rfl
  have e2 : Mᴴ * M = marg (A ∪ B) ρ := by
    rw [hM, (rootOf_isHermitian _).eq, rootOf_mul_self (hρ.marg _).psd]
  have e3 : place (B ∪ C) (Y * Yᴴ) = place B₀ (invRootOf (marg B₀ ρ)) *
      place (B₀ ∪ C) (marg (B₀ ∪ C) ρ) * place B₀ (invRootOf (marg B₀ ρ)) := by
    rw [hY, conjTranspose_mul, ← placeSub_conjTranspose, ← placeSub_conjTranspose,
      (rootOf_isHermitian _).eq, (invRootOf_isHermitian _).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (placeSub k2 _), ← map_mul (placeSub k2), rootOf_mul_self (hρ.marg _).psd,
      ← Matrix.mul_assoc, map_mul, map_mul, place_placeSub, place_placeSub]
  have e4 : M * marg (A ∪ B) (place (B ∪ C) (Y * Yᴴ)) = M := by
    rw [e3, marg_place_mul_mul k0, marg_place_marg_of_subset hC hS k0, ← map_mul, ← map_mul,
      invRootOf_mul_mul (hρ.marg _).psd]
    exact rootOf_mul_placeSub_suppOf hρ.psd k0
  obtain ⟨w₀⟩ := hρ.nonempty
  have h := H_vecJoint_mul hAB hC hS hBC w₀ e2 e4
  rw [e1]
  exact ⟨h.1, h.2.trans hρ.tr⟩

end Interpolants

section Paired
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- The canonical vector of a density is a unit vector. -/
theorem isDensity_canonical (hρ : IsDensity ρ) : IsDensity (ket (vecJoint (rootOf ρ))) :=
  isDensity_vecJoint (by rwa [rootOf_mul_conjTranspose hρ.psd])

theorem vnorm_eq_one_of_isDensity {n : Type*} [Fintype n] {v : n → ℂ} (h : IsDensity (ket v)) :
    vnorm v = 1 := by
  have h1 := h.tr
  rw [trace_ket] at h1
  have h2 : vnorm v ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg v) two_ne_zero).mp h2

theorem vnorm_canonical (hρ : IsDensity ρ) : vnorm (vecJoint (rootOf ρ)) = 1 :=
  vnorm_eq_one_of_isDensity (isDensity_canonical hρ)

/-- The entropies of the original registers in the canonical vector are those of the state. -/
theorem H_canonical_orig (hρ : IsDensity ρ) (A : Finset ι) :
    H (ket (vecJoint (rootOf ρ))) (orig A) = H ρ A := by
  rw [H_vecJoint_orig, rootOf_mul_conjTranspose hρ.psd]

/-- Eq. (152) with the continuity bound: one summand of Eq. (153). The site `a` is not moved yet, `A` are
the other sites of the end, and `B` is the current buffer. -/
theorem abs_H_canonical_sub_le (hρ : IsDensity ρ) {a : ι} (haA : a ∉ A) (haB : a ∉ B) (haC : a ∉ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : {a} ∪ A ∪ B ∪ C = univ) {u : ℝ}
    (hu : matHsNorm (rootOf ρ - interpolant ρ ({a} ∪ A ∪ B) C B) ≤ u) :
    |(H (ket (vecJoint (rootOf ρ))) (both ({a} ∪ A) ∪ orig B) -
        H (ket (vecJoint (rootOf ρ))) (both A ∪ orig ({a} ∪ B))) - (H ρ B - H ρ ({a} ∪ B))| ≤
      2 * (1 + Real.log (Fintype.card (R a))) * √u := by
  have hd1 : Disjoint ({a} ∪ A) B := disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr haB, hAB⟩
  have hd2 : Disjoint ({a} ∪ A ∪ B) C := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr haC, hAC⟩, hBC⟩
  have hd3 : Disjoint A ({a} ∪ B) := disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr haA, hAB⟩
  have hX : A ∪ ({a} ∪ B) = {a} ∪ A ∪ B := by rw [union_left_comm, union_assoc]
  set Ψ := vecJoint (interpolant ρ ({a} ∪ A ∪ B) C B) with hΨ
  have h1 := H_interpolant hρ hd1 hd2 hU (subset_refl B)
  have h2 := H_interpolant (B₀ := B) hρ hd3 (by rwa [hX]) (by rwa [hX]) subset_union_right
  rw [hX] at h2
  rw [← hΨ] at h1 h2
  have hΨd : IsDensity (ket Ψ) := ⟨ket_posSemidef _, h1.2⟩
  have hS : {(a, true)} ∪ (both A ∪ orig ({a} ∪ B)) = both ({a} ∪ A) ∪ orig B := by
    ext ⟨i, b⟩
    simp only [mem_union, mem_singleton, mem_both, mem_orig, Prod.mk.injEq]
    cases b
    · simp
      tauto
    · simp
  have h3 : trNorm (ket (vecJoint (rootOf ρ)) - ket Ψ) / 2 ≤ u := by
    have h4 := trNorm_ket_sub_le (vnorm_canonical hρ) (vnorm_eq_one_of_isDensity hΨd)
    rw [hΨ, ← vecJoint_sub, vnorm_vecJoint] at h4
    linarith
  have h := H_continuity (isDensity_canonical hρ) hΨd {(a, true)} (both A ∪ orig ({a} ∪ B)) h3
  rw [hS, h1.1, h2.1, sum_singleton] at h
  exact h

/-- **Eq. (153)**, the information between the paired ends in the canonical vector. The sites of the end `A`
are listed in the order in which they are moved into the bufferAt. The conditioner consists of the original
registers in `B` only, and the dimension of the end `A` does not enter. -/
theorem cmi_canonical_both_le (hρ : IsDensity ρ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : A ∪ B ∪ C = univ) {D : ℝ}
    (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) :
    cmi (ket (vecJoint (rootOf ρ))) (both A) (both C) (orig B) ≤
      14 * D * ∑ j ∈ range l.length,
        √(∑ k ∈ Ico j l.length, D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ)) := by
  subst hA
  have hD' : ∀ i ∈ l, 1 + Real.log (Fintype.card (R i)) ≤ D := fun i hi => hD i (List.mem_toFinset.mpr hi)
  have hC : (l.toFinset ∪ B)ᶜ = C := by
    refine compl_eq_comm.mp (Eq.symm ?_)
    refine eq_compl_iff_isCompl.mpr ⟨disjoint_union_left.mpr ⟨hAC, hBC⟩, ?_⟩
    rw [codisjoint_iff]
    exact hU
  set Φ := ket (vecJoint (rootOf ρ)) with hΦ
  set f : ℕ → ℝ := fun j => H Φ (both (endAt l j) ∪ orig (bufferAt B l j)) - H ρ (bufferAt B l j) with hf
  have hn : f l.length = 0 := by
    have h1 : both (∅ : Finset ι) ∪ orig (B ∪ l.toFinset) = orig (B ∪ l.toFinset) := by
      ext p; simp
    rw [hf]
    dsimp only
    rw [endAt_length, bufferAt_length, h1, hΦ, H_canonical_orig hρ, sub_self]
  have hstep : ∀ j ∈ range l.length, f j - f (j + 1) ≤
      7 * D * √(∑ k ∈ Ico j l.length, D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ)) := by
    intro j hj
    have hj' : j < l.length := mem_range.mp hj
    have ha : l[j] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem hj')
    have hdB := disjoint_endAt_bufferAt hl hAB j
    have hdC := disjoint_bufferAt (B := B) hAC hBC j
    have hX : {l[j]} ∪ endAt l (j + 1) ∪ bufferAt B l j = l.toFinset ∪ B := by
      rw [← endAt_eq hj', endAt_union_bufferAt]
    have h1 := hs_rootOf_sub_interpolant_le hρ hl hAB hAC hBC hU hD' hj'.le
    rw [← hX] at h1
    have h2 := abs_H_canonical_sub_le (A := endAt l (j + 1)) (B := bufferAt B l j) (C := C) hρ
      (getElem_notMem_endAt hl hj') (disjoint_left.mp hdB (getElem_mem_endAt hj'))
      (disjoint_left.mp hAC ha)
      (hdB.mono_left (by rw [endAt_eq hj']; exact subset_union_right))
      (hAC.mono_left (endAt_subset _ _)) hdC (by rw [hX, hU]) h1
    rw [← endAt_eq hj', ← bufferAt_succ hj'] at h2
    have hD0 := hD' _ (List.getElem_mem hj')
    have hlog := log_card_nonneg (R := R) l[j]
    set s := ∑ k ∈ Ico j l.length, D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ) with hs
    have h3 : ∑ k ∈ Ico j l.length, 11 * D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ) =
        11 * s := by
      rw [hs, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h3, Real.sqrt_mul (by norm_num)] at h2
    have h4 : √(11 : ℝ) ≤ 7 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h5 : 2 * (1 + Real.log (Fintype.card (R l[j]))) * (√11 * √s) ≤ 7 * D * √s := by
      have h6 : 2 * (1 + Real.log (Fintype.card (R l[j]))) * (√11 * √s) ≤ 2 * D * (7 / 2 * √s) := by
        have h7 := Real.sqrt_nonneg s
        have h8 : 0 ≤ D := by linarith
        have h9 : √11 * √s ≤ 7 / 2 * √s := mul_le_mul_of_nonneg_right h4 h7
        exact mul_le_mul (by linarith) h9 (by positivity) (by positivity)
      linarith
    have h6 := (le_abs_self _).trans h2
    rw [hf]
    dsimp only
    linarith
  have h0 : f 0 = ∑ j ∈ range l.length, (f j - f (j + 1)) := by
    rw [sum_range_sub', hn, sub_zero]
  have h1 : cmi Φ (both l.toFinset) (both C) (orig B) = 2 * f 0 := by
    rw [hΦ, cmi_vecJoint_both (rootOf_isHermitian ρ) hAB hC, H_canonical_orig hρ, hf]
    dsimp only
    rw [endAt_zero, bufferAt_zero]
  rw [h1, h0]
  have h2 := sum_le_sum hstep
  rw [← mul_sum] at h2
  linarith

/-- **The first line of Eq. (153)**: the unrotated product `√ρ_{AB} ρ_B^{-1/2} √ρ_{BC}` for an end `A` that
is listed site by site. -/
theorem hs_rootOf_sub_unrotated_le (hρ : IsDensity ρ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : A ∪ B ∪ C = univ) {D : ℝ}
    (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) :
    matHsNorm (rootOf ρ - rootOn (A ∪ B) ρ * invRootOn B ρ * rootOn (B ∪ C) ρ) ≤
      11 * D * ∑ j ∈ range l.length, cmi ρ (endAt l j) C (bufferAt B l j) ^ (1 / 3 : ℝ) := by
  subst hA
  have h := hs_rootOf_sub_interpolant_le hρ hl hAB hAC hBC hU
    (fun i hi => hD i (List.mem_toFinset.mpr hi)) (Nat.zero_le _)
  rw [bufferAt_zero, ← range_eq_Ico, ← mul_sum] at h
  exact h

end Paired

/-! ### Two distances -/

section TwoScales
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- The first line of Eq. (153) with two distances: the first `p` sites of the list see errors up to `δ₁`,
the others only errors up to `δ₂`. -/
theorem hs_rootOf_sub_unrotated_le_two (hρ : IsDensity ρ) {l : List ι} (hl : l.Nodup)
    (hA : l.toFinset = A) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hU : A ∪ B ∪ C = univ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) {p : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδ₂ : 0 ≤ δ₂) (h1 : ∀ j < l.length, cmi ρ (endAt l j) C (bufferAt B l j) ≤ δ₁)
    (h2 : ∀ j < l.length, p ≤ j → cmi ρ (endAt l j) C (bufferAt B l j) ≤ δ₂) :
    matHsNorm (rootOf ρ - rootOn (A ∪ B) ρ * invRootOn B ρ * rootOn (B ∪ C) ρ) ≤
      11 * D * (p * δ₁ ^ (1 / 3 : ℝ) + l.length * δ₂ ^ (1 / 3 : ℝ)) := by
  refine (hs_rootOf_sub_unrotated_le hρ hl hA hAB hAC hBC hU hD).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : ∀ j, 0 ≤ cmi ρ (endAt l j) C (bufferAt B l j) := fun j =>
    cmi_nonneg hρ (hAC.mono_left (hA ▸ endAt_subset l j)) _
  have h := sum_Ico_le_two (a := fun j => cmi ρ (endAt l j) C (bufferAt B l j) ^ (1 / 3 : ℝ)) (p := p)
    (Real.rpow_nonneg hδ₁ _) (Real.rpow_nonneg hδ₂ _)
    (fun k hk => Real.rpow_le_rpow (h0 k) (h1 k hk) (by norm_num))
    (fun k hk hp => Real.rpow_le_rpow (h0 k) (h2 k hk hp) (by norm_num)) 0
  rw [range_eq_Ico]
  refine h.trans (add_le_add_left ?_ _)
  split_ifs
  · exact le_rfl
  · positivity

/-- Eq. (153) with two distances. If the first `p` sites of the list see errors up to `δ₁` and the others only
errors up to `δ₂`, then `δ₁` enters only with powers of `p`, and not with the size of `A`. -/
theorem cmi_canonical_both_le_two (hρ : IsDensity ρ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hU : A ∪ B ∪ C = univ) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) {p : ℕ} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (h1 : ∀ j < l.length, cmi ρ (endAt l j) C (bufferAt B l j) ≤ δ₁)
    (h2 : ∀ j < l.length, p ≤ j → cmi ρ (endAt l j) C (bufferAt B l j) ≤ δ₂) :
    cmi (ket (vecJoint (rootOf ρ))) (both A) (both C) (orig B) ≤
      14 * D * (p * √(D * (p * δ₁ ^ (1 / 3 : ℝ) + l.length * δ₂ ^ (1 / 3 : ℝ))) +
        l.length * √(D * (l.length * δ₂ ^ (1 / 3 : ℝ)))) := by
  refine (cmi_canonical_both_le hρ hl hA hAB hAC hBC hU hD).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : ∀ j, 0 ≤ cmi ρ (endAt l j) C (bufferAt B l j) := fun j =>
    cmi_nonneg hρ (hAC.mono_left (hA ▸ endAt_subset l j)) _
  set d₁ := δ₁ ^ (1 / 3 : ℝ)
  set d₂ := δ₂ ^ (1 / 3 : ℝ)
  have hd₁ : 0 ≤ d₁ := Real.rpow_nonneg hδ₁ _
  have hd₂ : 0 ≤ d₂ := Real.rpow_nonneg hδ₂ _
  have h3 : ∀ j ∈ Ico 0 l.length,
      √(∑ k ∈ Ico j l.length, D * cmi ρ (endAt l k) C (bufferAt B l k) ^ (1 / 3 : ℝ)) ≤
      (if j < p then √(D * (p * d₁ + l.length * d₂)) else 0) + √(D * (l.length * d₂)) := by
    intro j _
    have h := sum_Ico_le_two (a := fun j => cmi ρ (endAt l j) C (bufferAt B l j) ^ (1 / 3 : ℝ)) (p := p)
      hd₁ hd₂ (fun k hk => Real.rpow_le_rpow (h0 k) (h1 k hk) (by norm_num))
      (fun k hk hp => Real.rpow_le_rpow (h0 k) (h2 k hk hp) (by norm_num)) j
    rw [← mul_sum]
    split_ifs at h ⊢
    · exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hD0)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · rw [zero_add] at h ⊢
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hD0)
  rw [range_eq_Ico]
  refine (sum_le_sum h3).trans ?_
  have h4 := sum_Ico_le_two (n := l.length) (p := p) (d₁ := √(D * (p * d₁ + l.length * d₂))) (d₂ := 0)
    (a := fun j => if j < p then √(D * (p * d₁ + l.length * d₂)) else 0) (Real.sqrt_nonneg _) le_rfl
    (fun k _ => by dsimp only; split_ifs; exacts [le_rfl, Real.sqrt_nonneg _])
    (fun k _ hk => (if_neg (not_lt.mpr hk)).le) 0
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero]
  refine add_le_add_left (h4.trans ?_) _
  rw [mul_zero, add_zero]
  split_ifs
  · exact le_rfl
  · positivity

end TwoScales

/-! ### The isometry (204) -/

section Emission
variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]

/-- A matrix `M` on a memory `P` and its complement `E`, as an operator from the copy of the memory to the
memory, the complement and the copy of the complement. This is the vector `vec M`, with the copy of the
memory as the input. -/
def memoryForm (M : Matrix (P × E) (P × E) ℂ) : Matrix (P × (E × E)) P ℂ :=
  of fun p q => M (p.1, p.2.1) (q, p.2.2)

/-- The operator `x ↦ x ⊗ |w w⟩`. -/
def pinned (P : Type*) [DecidableEq P] (w : E) : Matrix (P × (E × E)) P ℂ :=
  of fun p q => if p.2 = (w, w) ∧ p.1 = q then 1 else 0

/-- The isometry of Eq. (204), `V x = √σ (λ^{-1/2} x ⊗ vec 1)`, for a state `σ` on a memory `P` and its
complement `E`, where `λ = σ_P`. The output consists of the memory and of the emission, which is the
complement with its copy. On the kernel of `λ`, which is zero for a faithful `σ`, the vector `x` is sent to
`x ⊗ |w w⟩`. -/
def emission (σ : Matrix (P × E) (P × E) ℂ) (w : E) : Matrix (P × (E × E)) P ℂ :=
  memoryForm (rootOf σ) * invRootOf (matPtrace2 σ) + pinned P w * (1 - suppOf (matPtrace2 σ))

omit [DecidableEq P] [DecidableEq E] in
theorem hs_memoryForm (M : Matrix (P × E) (P × E) ℂ) : matHsNorm (memoryForm M) = matHsNorm M := by
  rw [matHsNorm, matHsNorm, matHsNormSq_eq_sum, matHsNormSq_eq_sum]
  congr 1
  simp only [memoryForm, of_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun p _ => sum_congr rfl fun d _ => sum_comm

omit [DecidableEq P] [DecidableEq E] in
theorem memoryForm_gram (M : Matrix (P × E) (P × E) ℂ) :
    (memoryForm M)ᴴ * memoryForm M = matPtrace2 (Mᴴ * M) := by
  ext q q'
  simp only [memoryForm, matPtrace2, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]

omit [DecidableEq P] in
theorem memoryForm_mul (M : Matrix (P × E) (P × E) ℂ) (T : Matrix P P ℂ) :
    memoryForm M * T = memoryForm (M * (T ⊗ₖ (1 : Matrix E E ℂ))) := by
  ext ⟨p, d, d'⟩ q
  simp only [memoryForm, of_apply, mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  refine sum_congr rfl fun q' _ => ?_
  rw [sum_eq_single d' (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem pinned_gram (w : E) : (pinned P w)ᴴ * pinned P w = 1 := by
  ext q q'
  simp only [pinned, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, one_apply]
  rw [sum_eq_single q (fun x _ hx => by simp [hx]) (by simp),
    sum_eq_single w (fun x _ hx => by simp [hx]) (by simp),
    sum_eq_single w (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem memoryForm_pinned (M : Matrix (P × E) (P × E) ℂ) (w : E) (q q' : P) :
    ((memoryForm M)ᴴ * pinned P w) q q' = star (M (q', w) (q, w)) := by
  simp only [memoryForm, pinned, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [sum_eq_single q' (fun x _ hx => by simp [hx]) (by simp),
    sum_eq_single w (fun x _ hx => by simp [hx]) (by simp),
    sum_eq_single w (fun x _ hx => by simp [hx]) (by simp)]
  simp

variable {σ : Matrix (P × E) (P × E) ℂ}

omit [Fintype P] [Fintype E] [DecidableEq P] in
theorem one_sub_kronecker [DecidableEq P] (T : Matrix P P ℂ) :
    (1 - T) ⊗ₖ (1 : Matrix E E ℂ) = 1 - T ⊗ₖ (1 : Matrix E E ℂ) := by
  rw [← one_kronecker_one]
  ext p q
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

/-- The support of a state lies in the support of its marginal. -/
theorem rootOf_mul_suppOf_ptrace (hσ : σ.PosSemidef) :
    rootOf σ * (suppOf (matPtrace2 σ) ⊗ₖ (1 : Matrix E E ℂ)) = rootOf σ := by
  have hm := posSemidef_matPtrace2 hσ
  set T := suppOf (matPtrace2 σ) with hT
  have h1 : (1 - T) * (1 - T) = 1 - T := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hT, suppOf_mul_self, sub_self,
      sub_zero]
  have h2 : (1 - T)ᴴ = 1 - T := by
    rw [conjTranspose_sub, conjTranspose_one, (suppOf_isHermitian _).eq]
  have h3 : rootOf σ * ((1 - T) ⊗ₖ (1 : Matrix E E ℂ)) = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, conjTranspose_kronecker, h2,
      conjTranspose_one, (rootOf_isHermitian _).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (rootOf _),
      rootOf_mul_self hσ, trace_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, h1, Matrix.one_mul]
    have h4 := trace_mul_matKron_left σ (1 - T)
    change (σ * ((1 - T) ⊗ₖ (1 : Matrix E E ℂ))).trace = _ at h4
    rw [h4, Matrix.mul_sub, Matrix.mul_one, mul_suppOf hm, sub_self, trace_zero]
  rw [one_sub_kronecker, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h3
  exact h3.symm

/-- On the canonical purification of `λ` the isometry (204) gives the canonical vector of `σ`. -/
theorem emission_mul_rootOf (hσ : σ.PosSemidef) (w : E) :
    emission σ w * rootOf (matPtrace2 σ) = memoryForm (rootOf σ) := by
  rw [emission, Matrix.add_mul, Matrix.mul_assoc, invRootOf_mul_rootOf, Matrix.mul_assoc, Matrix.sub_mul,
    Matrix.one_mul, suppOf_mul_rootOf, sub_self, Matrix.mul_zero, add_zero, memoryForm_mul,
    rootOf_mul_suppOf_ptrace hσ]

/-- The map (204) is an isometry. -/
theorem emission_isometry (hσ : σ.PosSemidef) (w : E) : (emission σ w)ᴴ * emission σ w = 1 := by
  have hm := posSemidef_matPtrace2 hσ
  set T := suppOf (matPtrace2 σ) with hT
  set J := invRootOf (matPtrace2 σ) with hJ
  have h1 : (1 - T) * (1 - T) = 1 - T := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hT, suppOf_mul_self, sub_self,
      sub_zero]
  have h2 : (1 - T)ᴴ = 1 - T := by
    rw [conjTranspose_sub, conjTranspose_one, (suppOf_isHermitian _).eq]
  have h3 : (memoryForm (rootOf σ))ᴴ * pinned P w * (1 - T) = 0 := by
    have h4 : rootOf σ * ((1 - T) ⊗ₖ (1 : Matrix E E ℂ)) = 0 := by
      rw [one_sub_kronecker, Matrix.mul_sub, Matrix.mul_one, rootOf_mul_suppOf_ptrace hσ,
        sub_self]
    ext q q'
    have h5 := congrFun (congrFun h4 (q, w)) (q', w)
    rw [mul_apply, Fintype.sum_prod_type, Matrix.zero_apply] at h5
    rw [mul_apply, Matrix.zero_apply, ← h5]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single w (fun y _ hy => by simp [hy]) (by simp), memoryForm_pinned, kroneckerMap_apply,
      one_apply_eq, mul_one, ← conjTranspose_apply, (rootOf_isHermitian σ).eq]
  have h6 : (1 - T)ᴴ * ((pinned P w)ᴴ * memoryForm (rootOf σ)) = 0 := by
    have := congrArg conjTranspose h3
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  rw [emission, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, ← hJ, ← hT]
  have e1 : Jᴴ * (memoryForm (rootOf σ))ᴴ * (memoryForm (rootOf σ) * J) = T := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (memoryForm _)ᴴ, memoryForm_gram, (rootOf_isHermitian _).eq,
      rootOf_mul_self hσ, ← Matrix.mul_assoc, (invRootOf_isHermitian _).eq, invRootOf_mul_mul hm]
  have e2 : Jᴴ * (memoryForm (rootOf σ))ᴴ * (pinned P w * (1 - T)) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (memoryForm _)ᴴ, h3, Matrix.mul_zero]
  have e3 : (1 - T)ᴴ * (pinned P w)ᴴ * (memoryForm (rootOf σ) * J) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pinned P w)ᴴ, ← Matrix.mul_assoc, h6, Matrix.zero_mul]
  have e4 : (1 - T)ᴴ * (pinned P w)ᴴ * (pinned P w * (1 - T)) = 1 - T := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pinned P w)ᴴ, pinned_gram, Matrix.one_mul, h2, h1]
  rw [e1, e2, e3, e4]
  abel

/-- For a faithful marginal the isometry is given by the formula (204) without a correction. -/
theorem emission_of_posDef (h : (matPtrace2 σ).PosDef) (w : E) :
    emission σ w = memoryForm (rootOf σ) * invRootOf (matPtrace2 σ) := by
  rw [emission, suppOf_of_posDef h, sub_self, Matrix.mul_zero, add_zero]

/-- The reduced memory after the emission. -/
theorem memory_emission (hσ : σ.PosSemidef) (w : E) :
    matPtrace2 (emission σ w * matPtrace2 σ * (emission σ w)ᴴ) = matPtrace2 σ := by
  have hm := posSemidef_matPtrace2 hσ
  have e : emission σ w * matPtrace2 σ * (emission σ w)ᴴ =
      memoryForm (rootOf σ) * (memoryForm (rootOf σ))ᴴ := by
    rw [← emission_mul_rootOf hσ w, conjTranspose_mul, (rootOf_isHermitian _).eq, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (rootOf _), rootOf_mul_self hm]
  rw [e]
  nth_rewrite 3 [← rootOf_mul_self hσ]
  nth_rewrite 4 [← (rootOf_isHermitian σ).eq]
  ext p p'
  simp only [memoryForm, matPtrace2, of_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun d _ => sum_comm

end Emission

/-! ### Isometries that act identically on some registers -/

section LocalIsometry
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} {A Q S : Finset ι} {E : Type*}

/-- The operator that acts as `V` on the registers in `S ⊆ Q` and as the identity on the other registers
of `Q`. Its output is `Q` together with a further system `E`. -/
def idOn [∀ i, DecidableEq (R i)] (h : S ⊆ Q) (V : Matrix (Part R S × E) (Part R S) ℂ) :
    Matrix (Part R Q × E) (Part R Q) ℂ :=
  of fun p q => if ∀ i : Q, (i : ι) ∉ S → p.1 i = q i then V (restrict₂ h p.1, p.2) (restrict₂ h q) else 0

variable [∀ i, DecidableEq (R i)]

theorem idOn_join (h : S ⊆ Q) (V : Matrix (Part R S × E) (Part R S) ℂ) (s s' : Part R S)
    (t t' : Part R (Q \ S)) (x : E) :
    idOn h V (join disjoint_sdiff (union_sdiff_of_subset h) (s, t), x)
      (join disjoint_sdiff (union_sdiff_of_subset h) (s', t')) = if t = t' then V (s, x) s' else 0 := by
  rw [idOn, of_apply]
  dsimp only
  rw [restrict₂_join_left, restrict₂_join_left]
  refine if_congr ⟨fun h1 => funext fun i => ?_, fun h1 i hi => ?_⟩ rfl rfl
  · have h2 := mem_sdiff.mp i.2
    have h3 := h1 ⟨i, h2.1⟩ h2.2
    exact (join_apply_right _ _ s t i.2 h2.1).symm.trans (h3.trans (join_apply_right _ _ s' t' i.2 h2.1))
  · have h2 : (i : ι) ∈ Q \ S := mem_sdiff.mpr ⟨i.2, hi⟩
    exact (join_apply_right _ _ s t h2 i.2).trans
      ((congrFun h1 _).trans (join_apply_right _ _ s' t' h2 i.2).symm)

theorem placeSub_join [∀ i, Fintype (R i)] (h : S ⊆ Q) (T : Matrix (Part R S) (Part R S) ℂ)
    (s s' : Part R S) (t t' : Part R (Q \ S)) :
    placeSub h T (join disjoint_sdiff (union_sdiff_of_subset h) (s, t))
      (join disjoint_sdiff (union_sdiff_of_subset h) (s', t')) = if t = t' then T s s' else 0 :=
  amp_apply _ T s s' t t'

variable [∀ i, Fintype (R i)]

theorem idOn_gram [Fintype E] (h : S ⊆ Q) (V W : Matrix (Part R S × E) (Part R S) ℂ) :
    (idOn h V)ᴴ * idOn h W = placeSub h (Vᴴ * W) := by
  ext q q'
  obtain ⟨⟨s, t⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q
  obtain ⟨⟨s', t'⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q'
  rw [placeSub_join, mul_apply, mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← (join disjoint_sdiff (union_sdiff_of_subset h)).sum_comp, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, idOn_join]
  split_ifs with h1
  · subst h1
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single t (fun v _ hv => by simp [hv]) (by simp)]
    simp
  · refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => sum_eq_zero fun x _ => ?_
    by_cases h2 : v = t
    · rw [if_neg fun h3 => h1 (h2.symm.trans h3), mul_zero]
    · rw [if_neg h2, star_zero, zero_mul]

theorem idOn_mul (h : S ⊆ Q) (V : Matrix (Part R S × E) (Part R S) ℂ)
    (T : Matrix (Part R S) (Part R S) ℂ) : idOn h V * placeSub h T = idOn h (V * T) := by
  ext ⟨q, x⟩ q'
  obtain ⟨⟨s, t⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q
  obtain ⟨⟨s', t'⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q'
  rw [idOn_join, mul_apply, mul_apply, ← (join disjoint_sdiff (union_sdiff_of_subset h)).sum_comp,
    Fintype.sum_prod_type]
  simp only [placeSub_join, idOn_join]
  split_ifs with h1
  · subst h1
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single t (fun v _ hv => by simp [hv]) (by simp)]
    simp
  · refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    by_cases h2 : v = t'
    · rw [if_neg fun h3 => h1 (h3.trans h2), zero_mul]
    · rw [if_neg h2, mul_zero]

/-- The identity on some registers and an isometry on the others give an isometry. -/
theorem idOn_isometry [Fintype E] (h : S ⊆ Q) {V : Matrix (Part R S × E) (Part R S) ℂ} (hV : Vᴴ * V = 1) :
    (idOn h V)ᴴ * idOn h V = 1 := by
  rw [idOn_gram, hV, map_one]

/-- `idOn h V` commutes with the operators on the registers that `V` does not touch. -/
theorem idOn_comm [Fintype E] [DecidableEq E] (h : S ⊆ Q) (hA : A ⊆ Q) (hd : Disjoint A S)
    (V : Matrix (Part R S × E) (Part R S) ℂ) (X : Matrix (Part R A) (Part R A) ℂ) :
    (placeSub hA X ⊗ₖ (1 : Matrix E E ℂ)) * idOn h V = idOn h V * placeSub hA X := by
  have hA' : A ⊆ Q \ S := subset_sdiff.mpr ⟨hA, hd⟩
  -- `X` acts on the second coordinate
  have key : ∀ (s s' : Part R S) (t t' : Part R (Q \ S)),
      placeSub hA X (join disjoint_sdiff (union_sdiff_of_subset h) (s, t))
        (join disjoint_sdiff (union_sdiff_of_subset h) (s', t')) =
        if s = s' then placeSub hA' X t t' else 0 := by
    intro s s' t t'
    have e : ∀ (s : Part R S) (t : Part R (Q \ S)),
        restrict₂ hA (join disjoint_sdiff (union_sdiff_of_subset h) (s, t)) = restrict₂ hA' t :=
      fun s t => funext fun i => join_apply_right _ _ s t (hA' i.2) (hA i.2)
    rw [placeSub_apply, placeSub_apply, e, e, ← ite_and]
    refine if_congr ⟨fun h1 => ⟨funext fun i => ?_, fun i hi => ?_⟩, fun h1 i hi => ?_⟩ rfl rfl
    · have h2 := h1 ⟨i, h i.2⟩ (disjoint_right.mp hd i.2)
      exact (join_apply_left _ _ s t i.2 (h i.2)).symm.trans
        (h2.trans (join_apply_left _ _ s' t' i.2 (h i.2)))
    · have h3 := (mem_sdiff.mp i.2).1
      have h2 := h1 ⟨i, h3⟩ hi
      exact (join_apply_right _ _ s t i.2 h3).symm.trans (h2.trans (join_apply_right _ _ s' t' i.2 h3))
    · by_cases h2 : (i : ι) ∈ S
      · exact (join_apply_left _ _ s t h2 i.2).trans
          ((congrFun h1.1 _).trans (join_apply_left _ _ s' t' h2 i.2).symm)
      · have h3 : (i : ι) ∈ Q \ S := mem_sdiff.mpr ⟨i.2, h2⟩
        exact (join_apply_right _ _ s t h3 i.2).trans
          ((h1.2 ⟨i, h3⟩ hi).trans (join_apply_right _ _ s' t' h3 i.2).symm)
  ext ⟨q, x⟩ q'
  obtain ⟨⟨s, t⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q
  obtain ⟨⟨s', t'⟩, rfl⟩ := (join disjoint_sdiff (union_sdiff_of_subset h)).surjective q'
  rw [mul_apply, mul_apply, Fintype.sum_prod_type,
    ← (join disjoint_sdiff (union_sdiff_of_subset h)).sum_comp,
    ← (join disjoint_sdiff (union_sdiff_of_subset h)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, idOn_join, key, one_apply]
  rw [sum_eq_single s (fun u _ hu => sum_eq_zero fun v _ => sum_eq_zero fun y _ => by simp [hu.symm])
    (by simp), sum_eq_single t' (fun v _ hv => sum_eq_zero fun y _ => by simp [hv]) (by simp),
    sum_eq_single x (fun y _ hy => by simp [hy.symm]) (by simp),
    sum_eq_single s' (fun u _ hu => sum_eq_zero fun v _ => by simp [hu]) (by simp),
    sum_eq_single t (fun v _ hv => by simp [hv.symm]) (by simp)]
  simp [mul_comm]

end LocalIsometry

section Memory
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A Q S : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

/-- A state of all registers, on the memory `Q` and its complement. -/
def splitAt (Q : Finset ι) (σ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Part R Q × Part R Qᶜ) (Part R Q × Part R Qᶜ) ℂ := σ.submatrix (glue Q) (glue Q)

omit [∀ i, DecidableEq (R i)] in
theorem matPtrace2_splitAt (Q : Finset ι) (σ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace2 (splitAt Q σ) = marg Q σ := rfl

theorem rootOf_splitAt (Q : Finset ι) (hσ : σ.PosSemidef) : rootOf (splitAt Q σ) = splitAt Q (rootOf σ) :=
  rootOf_submatrix (glue Q) hσ

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
/-- The canonical vector `vec M` in the form used for the isometry (204). -/
theorem memoryForm_splitAt (Q : Finset ι) (M : Matrix (Joint R) (Joint R) ℂ) (q q' : Part R Q)
    (d d' : Part R Qᶜ) : memoryForm (splitAt Q M) (q, (d, d')) q' =
      vecJoint M (doubled (glue Q (q, d), glue Q (q', d'))) := rfl

theorem memoryForm_place_mul (Z : Matrix (Joint R) (Joint R) ℂ) (T : Matrix (Part R Q) (Part R Q) ℂ) :
    memoryForm (splitAt Q (Z * place Q T)) = memoryForm (splitAt Q Z) * T := by
  rw [memoryForm_mul]
  congr 1
  rw [splitAt, ← submatrix_mul_equiv _ _ _ (glue Q), place, amp_submatrix]
  rfl

/-- An operator that does not touch the registers in `Q \ S`, as an operator from the copy of the memory
to the memory and the emission. -/
theorem memoryForm_place (h : S ⊆ Q) (hd : Disjoint S Qᶜ)
    (Z : Matrix (Part R (S ∪ Qᶜ)) (Part R (S ∪ Qᶜ)) ℂ) :
    memoryForm (splitAt Q (place (S ∪ Qᶜ) Z)) =
      idOn h (memoryForm (Z.submatrix (join hd rfl) (join hd rfl))) := by
  ext ⟨q, d, d'⟩ q'
  rw [idOn, of_apply, memoryForm, of_apply, splitAt, submatrix_apply, place_apply]
  have e : ∀ (q : Part R Q) (d : Part R Qᶜ),
      (S ∪ Qᶜ).restrict (glue Q (q, d)) = join hd rfl (restrict₂ h q, d) := by
    intro q d
    funext ⟨i, hi⟩
    change glue Q (q, d) i = _
    rcases mem_union.mp hi with h1 | h1
    · rw [glue_apply_mem _ _ (h h1), join_apply_left _ _ _ _ h1]
      rfl
    · rw [glue_apply_notMem _ _ (mem_compl.mp h1), join_apply_right _ _ _ _ h1]
  rw [e, e]
  refine if_congr ⟨fun h1 i hi => ?_, fun h1 i hi => ?_⟩ rfl rfl
  · have h2 := h1 i fun h3 => (mem_union.mp h3).elim hi fun h4 => mem_compl.mp h4 i.2
    rwa [glue_apply_mem _ _ i.2, glue_apply_mem _ _ i.2] at h2
  · have h2 : i ∈ Q := by
      by_contra h3
      exact hi (mem_union_right _ (mem_compl.mpr h3))
    rw [glue_apply_mem _ _ h2, glue_apply_mem _ _ h2]
    exact h1 ⟨i, h2⟩ fun h3 => hi (mem_union_left _ h3)

theorem placeSub_suppOf_mul_rootOf (hσ : σ.PosSemidef) (h : S ⊆ Q) :
    placeSub h (suppOf (marg S σ)) * rootOf (marg Q σ) = rootOf (marg Q σ) := by
  have h1 := congrArg conjTranspose (rootOf_mul_placeSub_suppOf hσ h)
  rwa [conjTranspose_mul, (rootOf_isHermitian _).eq, ← placeSub_conjTranspose,
    (suppOf_isHermitian _).eq] at h1

/-- The isometry of the reduction to `S ∪ Qᶜ`, extended by the identity to the memory `Q`, gives on the
canonical purification of `σ_Q` the unrotated product in the adjoint order. -/
theorem idOn_emission_mul_rootOf (hσ : σ.PosSemidef) (h : S ⊆ Q) (hd : Disjoint S Qᶜ) (w : Part R Qᶜ) :
    idOn h (emission (pair hd σ) w) * rootOf (marg Q σ) =
      memoryForm (splitAt Q (rootOn (S ∪ Qᶜ) σ * invRootOn S σ * rootOn Q σ)) := by
  set r := rootOf (marg Q σ) with hr
  have e1 : invRootOn S σ * rootOn Q σ = place Q (placeSub h (invRootOf (marg S σ)) * r) := by
    rw [map_mul, place_placeSub]
    rfl
  have e2 : rootOf (pair hd σ) =
      (rootOf (marg (S ∪ Qᶜ) σ)).submatrix (join hd rfl) (join hd rfl) :=
    rootOf_submatrix _ (marg_posSemidef _ hσ)
  have e3 : emission (pair hd σ) w * suppOf (marg S σ) =
      memoryForm (rootOf (pair hd σ)) * invRootOf (marg S σ) := by
    rw [emission, matPtrace2_pair, Matrix.add_mul, Matrix.mul_assoc, invRootOf_mul_suppOf,
      Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, suppOf_mul_self, sub_self, Matrix.mul_zero,
      add_zero]
  rw [Matrix.mul_assoc, e1, memoryForm_place_mul, rootOn, memoryForm_place h hd, ← e2,
    ← Matrix.mul_assoc, idOn_mul, ← e3, ← idOn_mul, Matrix.mul_assoc, hr, placeSub_suppOf_mul_rootOf hσ h]

end Memory

section Error
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A Q : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

/-- **The vector error `e_R` of Section 10.4.** Let `V` be the isometry (204) of the state `σ` with memory
`Q`, and let `A ⊆ Q`. Replace `V` by the isometry of the reduction of `σ` to `(Q \ A) ∪ Qᶜ`, tensored with the
identity on the registers `A`. On the canonical purification `√σ_Q` this changes the output, which is the
canonical vector of `σ`, by at most the bound in the first line of Eq. (153) for the ends `A` and `Qᶜ`. -/
theorem hs_emission_sub_le (hσ : IsDensity σ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAQ : A ⊆ Q) (hd : Disjoint (Q \ A) Qᶜ) (w : Part R Qᶜ) {D : ℝ}
    (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) :
    matHsNorm ((emission (splitAt Q σ) w - idOn sdiff_subset (emission (pair hd σ) w)) *
        rootOf (marg Q σ)) ≤
      11 * D * ∑ j ∈ range l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ) := by
  have hU : A ∪ Q \ A = Q := union_sdiff_of_subset hAQ
  have h1 := hs_rootOf_sub_unrotated_le hσ hl hA disjoint_sdiff
    (disjoint_compl_right.mono_left hAQ) hd (by rw [hU, union_compl]) hD
  rw [hU, ← matHsNorm_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    (rootOf_isHermitian σ).eq, (rootOn_isHermitian _ _).eq, (rootOn_isHermitian _ _).eq,
    (invRootOn_isHermitian _ _).eq, ← Matrix.mul_assoc] at h1
  have h2 : (emission (splitAt Q σ) w - idOn sdiff_subset (emission (pair hd σ) w)) * rootOf (marg Q σ) =
      memoryForm (splitAt Q (rootOf σ - rootOn (Q \ A ∪ Qᶜ) σ * invRootOn (Q \ A) σ * rootOn Q σ)) := by
    have h3 := emission_mul_rootOf (hσ.psd.submatrix (glue Q)) w
    change emission (splitAt Q σ) w * rootOf (marg Q σ) = memoryForm (rootOf (splitAt Q σ)) at h3
    rw [Matrix.sub_mul, h3, idOn_emission_mul_rootOf hσ.psd, rootOf_splitAt Q hσ.psd]
    rfl
  rw [h2, hs_memoryForm, splitAt, ThermalSeparability.hs_reindex]
  exact h1

/-- The statement of `hs_emission_sub_le` without explicit isometries: some isometry that acts identically on
the registers `A` of the memory carries the canonical purification of `σ_Q` close to the canonical vector
of `σ`. -/
theorem exists_isometry_idOn (hσ : IsDensity σ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAQ : A ⊆ Q) {D : ℝ} (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) :
    ∃ V : Matrix (Part R (Q \ A) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ A)) ℂ, Vᴴ * V = 1 ∧
      matHsNorm (memoryForm (splitAt Q (rootOf σ)) - idOn sdiff_subset V * rootOf (marg Q σ)) ≤
        11 * D * ∑ j ∈ range l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ) := by
  have hd : Disjoint (Q \ A) Qᶜ := disjoint_compl_right.mono_left sdiff_subset
  obtain ⟨w₀⟩ := hσ.nonempty
  set w : Part R Qᶜ := Qᶜ.restrict w₀
  refine ⟨emission (pair hd σ) w, emission_isometry (hσ.pair hd).psd w, ?_⟩
  have h := hs_emission_sub_le hσ hl hA hAQ hd w hD
  have h3 := emission_mul_rootOf (hσ.psd.submatrix (glue Q)) w
  change emission (splitAt Q σ) w * rootOf (marg Q σ) = memoryForm (rootOf (splitAt Q σ)) at h3
  rwa [Matrix.sub_mul, h3, rootOf_splitAt Q hσ.psd] at h

/-- An operator from the copy of the memory `Q` to the memory and the emission, as a vector on the registers
and their copies. -/
def asVector (Q : Finset ι) (T : Matrix (Part R Q × (Part R Qᶜ × Part R Qᶜ)) (Part R Q) ℂ)
    (w : Joint (Doubled R)) : ℂ :=
  T (Q.restrict fun i => w (i, false), (Qᶜ.restrict fun i => w (i, false), Qᶜ.restrict fun i => w (i, true)))
    (Q.restrict fun i => w (i, true))

omit [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem asVector_memoryForm (Q : Finset ι) (M : Matrix (Joint R) (Joint R) ℂ) :
    asVector Q (memoryForm (splitAt Q M)) = vecJoint M := by
  funext w
  change M (glue Q _) (glue Q _) = _
  rw [glue_restrict, glue_restrict]
  rfl

omit [∀ i, DecidableEq (R i)] in
theorem vnorm_asVector (Q : Finset ι) (T : Matrix (Part R Q × (Part R Qᶜ × Part R Qᶜ)) (Part R Q) ℂ) :
    vnorm (asVector Q T) = matHsNorm T := by
  let M : Matrix (Joint R) (Joint R) ℂ :=
    of fun x y => T (Q.restrict x, (Qᶜ.restrict x, Qᶜ.restrict y)) (Q.restrict y)
  have h1 : memoryForm (splitAt Q M) = T := by
    ext ⟨q, d, d'⟩ q'
    change T (Q.restrict (glue Q (q, d)), (Qᶜ.restrict (glue Q (q, d)), Qᶜ.restrict (glue Q (q', d'))))
      (Q.restrict (glue Q (q', d'))) = _
    simp only [restrict_glue, restrict_compl_glue]
  rw [← h1, asVector_memoryForm, vnorm_vecJoint, hs_memoryForm, splitAt, ThermalSeparability.hs_reindex]

/-- `exists_isometry_idOn` for vectors on the registers and their copies: the distance of the canonical vector
of `σ` from the vector that some isometry with the identity on `A` produces from the canonical
purification of `σ_Q`. -/
theorem exists_isometry_vnorm_le (hσ : IsDensity σ) {l : List ι} (hl : l.Nodup) (hA : l.toFinset = A)
    (hAQ : A ⊆ Q) {D : ℝ} (hD : ∀ i ∈ A, 1 + Real.log (Fintype.card (R i)) ≤ D) :
    ∃ V : Matrix (Part R (Q \ A) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ A)) ℂ, Vᴴ * V = 1 ∧
      vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V * rootOf (marg Q σ))) ≤
        11 * D * ∑ j ∈ range l.length, cmi σ (endAt l j) Qᶜ (bufferAt (Q \ A) l j) ^ (1 / 3 : ℝ) := by
  obtain ⟨V, hV, h⟩ := exists_isometry_idOn hσ hl hA hAQ hD
  refine ⟨V, hV, ?_⟩
  rw [← asVector_memoryForm Q (rootOf σ)]
  exact (vnorm_asVector Q (memoryForm (splitAt Q (rootOf σ)) -
    idOn sdiff_subset V * rootOf (marg Q σ))).trans_le h

end Error

/-! ### Substituting an isometry -/

section Substitution

/-- **The removal bound of Section 10.4.** Replacing an isometry `V` by `W` changes the output on a state with
an arbitrary reference `Z` by at most `2 ‖(V - W) √λ‖₂` in trace norm, where `λ` is the reduction of the state
to the input. -/
theorem trNorm_isometry_sub_le {P O Z : Type*} [Fintype P] [Fintype O] [Fintype Z] [DecidableEq P]
    [DecidableEq O] [DecidableEq Z] {V W : Matrix O P ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    {ω : Matrix (P × Z) (P × Z) ℂ} (hω : IsDensity ω) :
    trNorm ((V ⊗ₖ (1 : Matrix Z Z ℂ)) * ω * (V ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ -
        (W ⊗ₖ (1 : Matrix Z Z ℂ)) * ω * (W ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ) ≤
      2 * matHsNorm ((V - W) * rootOf (matPtrace2 ω)) := by
  have hm := posSemidef_matPtrace2 hω.psd
  have key : ∀ T : Matrix O P ℂ, matHsNorm ((T ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω) ^ 2 =
      (Tᴴ * T * matPtrace2 ω).trace.re := by
    intro T
    have h1 := trace_mul_matKron_left ω (Tᴴ * T)
    change (ω * ((Tᴴ * T) ⊗ₖ (1 : Matrix Z Z ℂ))).trace = _ at h1
    rw [hs_sq_eq_trace, conjTranspose_mul, (rootOf_isHermitian ω).eq, conjTranspose_kronecker,
      conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc (Tᴴ ⊗ₖ _), ← mul_kronecker_mul,
      Matrix.one_mul, trace_mul_comm, Matrix.mul_assoc, rootOf_mul_self hω.psd, trace_mul_comm, h1,
      trace_mul_comm]
  have h1 : ∀ T : Matrix O P ℂ, Tᴴ * T = 1 →
      ∑ _a : Unit, matHsNorm ((T ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω) ^ 2 = 1 := fun T hT => by
    rw [Fintype.sum_unique, key, hT, Matrix.one_mul, trace_matPtrace2, hω.tr, Complex.one_re]
  have h2 := trNorm_sum_gram_sub_le (h1 V hV) (h1 W hW)
  have h3 : ∀ T : Matrix O P ℂ, (T ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω *
      ((T ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω)ᴴ =
        (T ⊗ₖ (1 : Matrix Z Z ℂ)) * ω * (T ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ := fun T => by
    rw [conjTranspose_mul, (rootOf_isHermitian ω).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (rootOf ω),
      rootOf_mul_self hω.psd, ← Matrix.mul_assoc]
  have h4 : (V ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω - (W ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω =
      ((V - W) ⊗ₖ (1 : Matrix Z Z ℂ)) * rootOf ω := by
    rw [← Matrix.sub_mul]
    congr 1
    ext p q
    simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  have h5 : matHsNorm ((V - W) * rootOf (matPtrace2 ω)) ^ 2 =
      ((V - W)ᴴ * (V - W) * matPtrace2 ω).trace.re := by
    rw [hs_sq_eq_trace, conjTranspose_mul, (rootOf_isHermitian _).eq, Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc (V - W)ᴴ, Matrix.mul_assoc, rootOf_mul_self hm]
  rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, h3, h3, h4, key, ← h5,
    Real.sqrt_sq (matHsNorm_nonneg _)] at h2
  exact h2

/-- Observables on the registers that `idOn h V` does not touch are unchanged. -/
theorem idOn_conj {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A Q S : Finset ι} {E : Type*} [Fintype E] [DecidableEq E] (h : S ⊆ Q)
    (hA : A ⊆ Q) (hd : Disjoint A S) {V : Matrix (Part R S × E) (Part R S) ℂ} (hV : Vᴴ * V = 1)
    (X : Matrix (Part R A) (Part R A) ℂ) :
    (idOn h V)ᴴ * (placeSub hA X ⊗ₖ (1 : Matrix E E ℂ)) * idOn h V = placeSub hA X := by
  rw [Matrix.mul_assoc, idOn_comm h hA hd, ← Matrix.mul_assoc, idOn_isometry h hV, Matrix.one_mul]

end Substitution

/-! ### Emissions as channels on registers -/

section Emit
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A Q S E Z : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- Kraus matrices of the channel that discards the registers `E`, applies `V` to the registers `Q`, and
writes the second output of `V` into `E`. -/
def emitKraus (Q E : Finset ι) (V : Matrix (Part R Q × Part R E) (Part R Q) ℂ) (x : Part R E) :
    Matrix (Part R (Q ∪ E)) (Part R (Q ∪ E)) ℂ :=
  of fun u v => if restrict₂ subset_union_right v = x then
    V (restrict₂ subset_union_left u, restrict₂ subset_union_right u) (restrict₂ subset_union_left v) else 0

/-- Apply `V` to the memory `Q` and write the emission into the registers `E`, whose previous content is
discarded. -/
def emit (Q E : Finset ι) (V : Matrix (Part R Q × Part R E) (Part R Q) ℂ) :
    Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ := chan (Q ∪ E) (emitKraus Q E V)

omit [Fintype ι] [∀ i, Fintype (R i)] in
theorem emitKraus_join (hd : Disjoint Q E) (V : Matrix (Part R Q × Part R E) (Part R Q) ℂ)
    (x : Part R E) (p q : Part R Q × Part R E) :
    emitKraus Q E V x (join hd rfl p) (join hd rfl q) = if q.2 = x then V p q.1 else 0 := by
  rw [emitKraus, of_apply, restrict₂_join_left hd rfl, restrict₂_join_left hd rfl,
    restrict₂_join_right hd rfl, restrict₂_join_right hd rfl]

omit [Fintype ι] [∀ i, Fintype (R i)] in
theorem emitKraus_sub (V W : Matrix (Part R Q × Part R E) (Part R Q) ℂ) (x : Part R E) :
    emitKraus Q E V x - emitKraus Q E W x = emitKraus Q E (V - W) x := by
  ext u v
  simp only [emitKraus, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem sum_emitKraus_gram (hd : Disjoint Q E) (V W : Matrix (Part R Q × Part R E) (Part R Q) ℂ) :
    ∑ x, (emitKraus Q E V x)ᴴ * emitKraus Q E W x = placeSub subset_union_left (Vᴴ * W) := by
  ext u v
  obtain ⟨⟨q, y⟩, rfl⟩ := (join hd rfl).surjective u
  obtain ⟨⟨q', y'⟩, rfl⟩ := (join hd rfl).surjective v
  rw [Matrix.sum_apply, placeSub_apply, restrict₂_join_left hd rfl, restrict₂_join_left hd rfl]
  simp only [mul_apply, conjTranspose_apply]
  have k : (∀ i : (Q ∪ E : Finset ι), (i : ι) ∉ Q →
      join hd rfl (q, y) i = join hd rfl (q', y') i) ↔ y = y' := by
    refine ⟨fun h => funext fun i => ?_, fun h i hi => ?_⟩
    · have h1 := h ⟨i, mem_union_right _ i.2⟩ (disjoint_right.mp hd i.2)
      rwa [join_apply_right _ _ _ _ i.2, join_apply_right _ _ _ _ i.2] at h1
    · have h1 := (mem_union.mp i.2).resolve_left hi
      rw [join_apply_right _ _ _ _ h1, join_apply_right _ _ _ _ h1, h]
  rw [if_congr k rfl rfl, sum_congr rfl fun x _ => ((join hd rfl).sum_comp fun u =>
    star (emitKraus Q E V x u (join hd rfl (q, y))) * emitKraus Q E W x u (join hd rfl (q', y'))).symm]
  simp only [emitKraus_join]
  split_ifs with h
  · subst h
    rw [sum_eq_single y (fun x _ hx => sum_eq_zero fun p _ => by simp [hx.symm]) (by simp)]
    simp
  · refine sum_eq_zero fun x _ => sum_eq_zero fun p _ => ?_
    by_cases h1 : y = x
    · rw [if_neg (show ¬ y' = x from fun h2 => h (h1.trans h2.symm)), mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

omit [Fintype ι] in
/-- For an isometry the emission is a channel. -/
theorem sum_emitKraus (hd : Disjoint Q E) {V : Matrix (Part R Q × Part R E) (Part R Q) ℂ}
    (hV : Vᴴ * V = 1) : ∑ x, (emitKraus Q E V x)ᴴ * emitKraus Q E V x = 1 := by
  rw [sum_emitKraus_gram hd, hV, map_one]

theorem isDensity_emit (hρ : IsDensity ρ) (hd : Disjoint Q E)
    {V : Matrix (Part R Q × Part R E) (Part R Q) ℂ} (hV : Vᴴ * V = 1) : IsDensity (emit Q E V ρ) :=
  isDensity_chan hρ (sum_emitKraus hd hV)

/-- Emissions do not change the reductions to other registers. -/
theorem marg_emit_of_disjoint (hd : Disjoint Q E) {V : Matrix (Part R Q × Part R E) (Part R Q) ℂ}
    (hV : Vᴴ * V = 1) (h : Disjoint A (Q ∪ E)) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (emit Q E V ρ) = marg A ρ := marg_chan_of_disjoint (sum_emitKraus hd hV) h ρ

/-- An emission by an isometry that acts identically on `Q \ S` is an emission from the memory `S`. -/
theorem emit_idOn (hd : Disjoint Q E) (h : S ⊆ Q) (V : Matrix (Part R S × Part R E) (Part R S) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : emit Q E (idOn h V) ρ = emit S E V ρ := by
  have hS : S ∪ E ⊆ Q ∪ E := union_subset_union_left h
  have key : ∀ x, emitKraus Q E (idOn h V) x = placeSub hS (emitKraus S E V x) := by
    intro x
    ext u v
    rw [emitKraus, of_apply, placeSub_apply, emitKraus, of_apply, idOn, of_apply]
    have k : (∀ i : Q, (i : ι) ∉ S → restrict₂ (subset_union_left : Q ⊆ Q ∪ E) u i =
        restrict₂ (subset_union_left : Q ⊆ Q ∪ E) v i) ↔
        ∀ i : (Q ∪ E : Finset ι), (i : ι) ∉ S ∪ E → u i = v i := by
      refine ⟨fun h1 i hi => ?_, fun h1 i hi => ?_⟩
      · rw [mem_union, not_or] at hi
        exact h1 ⟨i, (mem_union.mp i.2).resolve_right hi.2⟩ hi.1
      · refine h1 ⟨i, mem_union_left _ i.2⟩ fun h2 => ?_
        exact (mem_union.mp h2).elim hi (disjoint_left.mp hd i.2)
    rw [if_congr k rfl rfl]
    by_cases h1 : ∀ i : (Q ∪ E : Finset ι), (i : ι) ∉ S ∪ E → u i = v i
    · rw [if_pos h1, if_pos h1]
      rfl
    · rw [if_neg h1, if_neg h1, ite_self]
  rw [emit, emit, chan_apply, chan_apply]
  simp only [key, place_placeSub]

/-- The removal bound of Section 10.4 for emissions into registers. -/
theorem trNorm_emit_sub_le (hρ : IsDensity ρ) (hd : Disjoint Q E)
    {V W : Matrix (Part R Q × Part R E) (Part R Q) ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    trNorm (emit Q E V ρ - emit Q E W ρ) ≤ 2 * matHsNorm ((V - W) * rootOf (marg Q ρ)) := by
  have hm := (hρ.marg Q).psd
  have key : ∀ T : Matrix (Part R Q × Part R E) (Part R Q) ℂ,
      ∑ x, matHsNorm (place (Q ∪ E) (emitKraus Q E T x) * rootOf ρ) ^ 2 =
        (Tᴴ * T * marg Q ρ).trace.re := by
    intro T
    have h1 : ∀ x, matHsNorm (place (Q ∪ E) (emitKraus Q E T x) * rootOf ρ) ^ 2 =
        (ρ * place (Q ∪ E) ((emitKraus Q E T x)ᴴ * emitKraus Q E T x)).trace.re := fun x => by
      rw [hs_sq_eq_trace, conjTranspose_mul, (rootOf_isHermitian ρ).eq, ← place_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (place _ _), ← map_mul, trace_mul_comm, Matrix.mul_assoc,
        rootOf_mul_self hρ.psd, trace_mul_comm]
    simp only [h1]
    rw [← Complex.re_sum, ← trace_sum, ← mul_sum, ← map_sum, sum_emitKraus_gram hd, place_placeSub,
      ← trace_marg_mul, trace_mul_comm]
  have h1 : ∀ T : Matrix (Part R Q × Part R E) (Part R Q) ℂ, Tᴴ * T = 1 →
      ∑ x, matHsNorm (place (Q ∪ E) (emitKraus Q E T x) * rootOf ρ) ^ 2 = 1 := fun T hT => by
    rw [key, hT, Matrix.one_mul, trace_marg, hρ.tr, Complex.one_re]
  have h2 := trNorm_sum_gram_sub_le (h1 V hV) (h1 W hW)
  have h3 : ∀ T : Matrix (Part R Q × Part R E) (Part R Q) ℂ,
      ∑ x, place (Q ∪ E) (emitKraus Q E T x) * rootOf ρ *
        (place (Q ∪ E) (emitKraus Q E T x) * rootOf ρ)ᴴ = emit Q E T ρ := fun T => by
    rw [emit, chan_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [conjTranspose_mul, (rootOf_isHermitian ρ).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (rootOf ρ),
      rootOf_mul_self hρ.psd, ← Matrix.mul_assoc]
  have h5 : matHsNorm ((V - W) * rootOf (marg Q ρ)) ^ 2 =
      ((V - W)ᴴ * (V - W) * marg Q ρ).trace.re := by
    rw [hs_sq_eq_trace, conjTranspose_mul, (rootOf_isHermitian _).eq, Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc (V - W)ᴴ, Matrix.mul_assoc, rootOf_mul_self hm]
  simp only [← Matrix.sub_mul, ← map_sub, emitKraus_sub] at h2
  rw [h3, h3, key, ← h5, Real.sqrt_sq (matHsNorm_nonneg _)] at h2
  exact h2

/-- **Removing an emission.** If `V` is close to an isometry that acts identically on the registers of `Q` off
`S`, then the emission by `V` nearly preserves the reductions to regions `A` that avoid `S` and `E`. Such a
region may contain the registers of the memory off `S`, earlier emissions, records and references. -/
theorem trNorm_marg_emit_sub_le (hρ : IsDensity ρ) (hd : Disjoint Q E) (h : S ⊆ Q)
    {V : Matrix (Part R Q × Part R E) (Part R Q) ℂ} {V' : Matrix (Part R S × Part R E) (Part R S) ℂ}
    (hV : Vᴴ * V = 1) (hV' : V'ᴴ * V' = 1) (hA : Disjoint A (S ∪ E)) :
    trNorm (marg A (emit Q E V ρ) - marg A ρ) ≤ 2 * matHsNorm ((V - idOn h V') * rootOf (marg Q ρ)) := by
  rw [← marg_emit_of_disjoint (hd.mono_left h) hV' hA ρ, ← emit_idOn hd h V']
  exact (trNorm_marg_sub_le _ _ _).trans (trNorm_emit_sub_le hρ hd hV (idOn_isometry h hV'))

omit [∀ i, DecidableEq (R i)] in
/-- The reduction to `Q ∪ Z`, computed from the one to `Q ∪ E ∪ Z`. -/
theorem pair_eq_sum_chart (hd : Disjoint Q E) (hZ : Disjoint (Q ∪ E) Z) (hQZ : Disjoint Q Z)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (q q' : Part R Q) (z z' : Part R Z) :
    pair hQZ ρ (q, z) (q', z') = ∑ x : Part R E, marg (Q ∪ E ∪ Z) ρ (chart hd hZ rfl ((q, x), z))
      (chart hd hZ rfl ((q', x), z')) := by
  have hd' : Disjoint (Q ∪ Z) E :=
    disjoint_union_left.mpr ⟨hd, (hZ.mono_left subset_union_right).symm⟩
  have hS : Q ∪ Z ∪ E = Q ∪ E ∪ Z := union_right_comm Q Z E
  have e : ∀ (q : Part R Q) (z : Part R Z) (x : Part R E),
      join hd' hS (join hQZ rfl (q, z), x) = chart hd hZ rfl ((q, x), z) := by
    intro q z x
    funext ⟨i, hi⟩
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h | h
      · rw [chart_apply_left _ _ _ _ h, join_apply_left _ _ _ _ (mem_union_left _ h),
          join_apply_left _ _ _ _ h]
      · rw [chart_apply_mid _ _ _ _ h, join_apply_right _ _ _ _ h]
    · rw [chart_apply_right _ _ _ _ h, join_apply_left _ _ _ _ (mem_union_right _ h),
        join_apply_right _ _ _ _ h]
  rw [pair_eq, submatrix_apply, ← ptr_join hd' hS ρ, ptr_apply]
  exact sum_congr rfl fun x _ => by rw [e, e]

/-- The output of an emission, together with any other registers `Z`: it is `(V ⊗ 1) ρ_{QZ} (V ⊗ 1)ᴴ`. -/
theorem marg_emit (hd : Disjoint Q E) (hZ : Disjoint (Q ∪ E) Z) (hQZ : Disjoint Q Z)
    (V : Matrix (Part R Q × Part R E) (Part R Q) ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (marg (Q ∪ E ∪ Z) (emit Q E V ρ)).submatrix (chart hd hZ rfl) (chart hd hZ rfl) =
      (V ⊗ₖ (1 : Matrix (Part R Z) (Part R Z) ℂ)) * pair hQZ ρ *
        (V ⊗ₖ (1 : Matrix (Part R Z) (Part R Z) ℂ))ᴴ := by
  have hS : Q ∪ E ⊆ Q ∪ E ∪ Z := subset_union_left
  have h1 : ∀ x, (marg (Q ∪ E ∪ Z) (place (Q ∪ E) (emitKraus Q E V x) * ρ *
      (place (Q ∪ E) (emitKraus Q E V x))ᴴ)).submatrix (chart hd hZ rfl) (chart hd hZ rfl) =
      ((emitKraus Q E V x).submatrix (join hd rfl) (join hd rfl) ⊗ₖ
          (1 : Matrix (Part R Z) (Part R Z) ℂ)) *
        (marg (Q ∪ E ∪ Z) ρ).submatrix (chart hd hZ rfl) (chart hd hZ rfl) *
        ((emitKraus Q E V x).submatrix (join hd rfl) (join hd rfl) ⊗ₖ
          (1 : Matrix (Part R Z) (Part R Z) ℂ))ᴴ := fun x => by
    rw [marg_place_conj hS, ← placeSub_chart_left hd hZ rfl hS, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv]
  ext ⟨a, z⟩ ⟨a', z'⟩
  have h2 : (marg (Q ∪ E ∪ Z) (emit Q E V ρ)).submatrix (chart hd hZ rfl) (chart hd hZ rfl) (a, z) (a', z') =
      ∑ x, (marg (Q ∪ E ∪ Z) (place (Q ∪ E) (emitKraus Q E V x) * ρ *
        (place (Q ∪ E) (emitKraus Q E V x))ᴴ)).submatrix (chart hd hZ rfl) (chart hd hZ rfl)
          (a, z) (a', z') := by
    rw [emit, chan_apply, map_sum]
    simp only [submatrix_apply, Matrix.sum_apply]
  have h3 : ∀ x : Part R E, (marg (Q ∪ E ∪ Z) (place (Q ∪ E) (emitKraus Q E V x) * ρ *
        (place (Q ∪ E) (emitKraus Q E V x))ᴴ)).submatrix (chart hd hZ rfl) (chart hd hZ rfl)
          (a, z) (a', z') =
      ∑ q, ∑ q', V a q * marg (Q ∪ E ∪ Z) ρ (chart hd hZ rfl ((q, x), z))
        (chart hd hZ rfl ((q', x), z')) * star (V a' q') := by
    intro x
    rw [h1, kron_conj_apply, Fintype.sum_prod_type]
    simp only [submatrix_apply, emitKraus_join, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single x (fun y _ hy => sum_eq_zero fun q' _ => sum_eq_zero fun y' _ => by simp [hy])
      (by simp)]
    refine sum_congr rfl fun q' _ => ?_
    rw [sum_eq_single x (fun y _ hy => by simp [hy]) (by simp), if_pos rfl, if_pos rfl]
  rw [h2, sum_congr rfl fun x _ => h3 x, kron_conj_apply, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q' _ => ?_
  rw [pair_eq_sum_chart hd hZ hQZ, mul_sum, sum_mul]

/-- The memory after an emission. -/
theorem marg_memory_emit (hd : Disjoint Q E) (V : Matrix (Part R Q × Part R E) (Part R Q) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg Q (emit Q E V ρ) = matPtrace2 (V * marg Q ρ * Vᴴ) := by
  have h := congrArg matPtrace2 (marg_emit hd (disjoint_empty_right _) (disjoint_empty_right _) V ρ)
  rw [show matPtrace2 ((marg (Q ∪ E ∪ ∅) (emit Q E V ρ)).submatrix
      (chart hd (disjoint_empty_right _) rfl) (chart hd (disjoint_empty_right _) rfl)) =
      (marg (Q ∪ E) (emit Q E V ρ)).submatrix (join hd rfl) (join hd rfl) from
        matPtrace2_join₃ hd (disjoint_empty_right _) _, matPtrace2_kron_conj, matPtrace2_pair] at h
  rw [← matPtrace2_marg hd rfl, h]

end Emit

section Relabel
variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] {R : ι → Type*} [∀ i, DecidableEq (R i)]
  {S Q : Finset ι'} {E E' : Type*}

/-- `idOn` for a family of registers and for its image in a larger family. -/
theorem idOn_map (φ : ι' ↪ ι) (h : S ⊆ Q) (e : E' ≃ E)
    (V : Matrix (Part (fun j => R (φ j)) S × E) (Part (fun j => R (φ j)) S) ℂ) :
    idOn (map_subset_map.mpr h) (V.submatrix ((mapPart φ rfl).symm.prodCongr e) (mapPart φ rfl).symm) =
      (idOn h V).submatrix ((mapPart φ rfl).symm.prodCongr e) (mapPart φ rfl).symm := by
  have k : ∀ (T : Finset ι') (u : Part R (T.map φ)) (j : ι') (hj : j ∈ T),
      (mapPart φ rfl).symm u ⟨j, hj⟩ = u ⟨φ j, mem_map_of_mem φ hj⟩ := by
    intro T u j hj
    obtain ⟨w, rfl⟩ := (mapPart (R := R) φ (rfl : T.map φ = T.map φ)).surjective u
    rw [Equiv.symm_apply_apply, mapPart_apply φ rfl w hj]
  ext ⟨u, x⟩ v
  rw [submatrix_apply, idOn, idOn, of_apply, of_apply, submatrix_apply]
  have k1 : ∀ u : Part R (Q.map φ), restrict₂ (π := fun j => R (φ j)) h ((mapPart φ rfl).symm u) =
      (mapPart φ rfl).symm (restrict₂ (map_subset_map.mpr h) u) := fun u => funext fun j =>
    (k Q u j (h j.2)).trans (k S (restrict₂ (map_subset_map.mpr h) u) j j.2).symm
  refine if_congr ⟨fun h1 j hj => ?_, fun h1 i hi => ?_⟩ ?_ rfl
  · have h2 := h1 ⟨φ j, mem_map_of_mem φ j.2⟩ fun h3 => hj ((mem_map' φ).mp h3)
    change (mapPart φ rfl).symm u j = (mapPart φ rfl).symm v j
    rw [k Q u j j.2, k Q v j j.2]
    exact h2
  · obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi'
    have h2 := h1 ⟨j, hj⟩ fun h3 => hi (mem_map_of_mem φ h3)
    change (mapPart φ rfl).symm u ⟨j, hj⟩ = (mapPart φ rfl).symm v ⟨j, hj⟩ at h2
    rwa [k Q u j hj, k Q v j hj] at h2
  · change V _ _ = V _ _
    simp only [Equiv.prodCongr_apply, Prod.map_apply]
    rw [k1, k1]

end Relabel

end Reg

end GibbsDepth
