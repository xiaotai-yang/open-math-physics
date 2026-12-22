import GibbsDepth.LinkedOperations
import GibbsDepth.Insertion

/-!
# Auxiliary results for linked operations at a cut around a region of spins

`LinkedOperations.lean` proves Proposition 10 for matrices on a product `o × ι` of an outside and an inside.
This file prepares the version for operators on spins in `LinkedCut.lean`.

* **The coordinates of a cut.** `toCut N` is the star isomorphism between the operators on `V` and the
  matrices on the words off `N` times the words on `N`. An operator off `N` becomes `A ⊗ 1` and an operator
  on `N` becomes `1 ⊗ B`. The isomorphism respects norms, inverses, exponentials, real-time evolutions, the
  order and the partial trace over `N`.
* **Lemma 18 for operators of any size.** In `polar_fixed` the operator `b` is Hermitian of norm at most
  `1 + Λ'`. It is close to the evolution of an interaction term, so it need not be unitary or small.
* **Scalars.** `bandErr` is the error in the hypotheses of `linked_operations`. By `bandErr_le` the final
  error is at most `linkedErr`, which is explicit up to the absolute constant `linkedConst`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

open PolarLog EvoAux LinkedOperations Insertion

/-- The absolute constant of `linked_cut`. -/
def linkedConst : ℝ := 10 ^ 4 * (1 + polarConst)

/-- **The error of the linked operations at a cut.** Here `ε` bounds the locality estimates up to the time
`T`, `Λ` is the log cost of the ratios, and `Λ'` bounds the norm of the Hamiltonian of the band. The norm
enters through its logarithm and through the tail `e^{-T}`. -/
def linkedErr (ε Λ Λ' T : ℝ) : ℝ :=
  linkedConst * ((1 + Λ) ^ 2 * (1 + T) ^ 2) *
    ((1 + Real.log (1 + Λ')) * ε + (1 + Λ') * Real.exp (-T))

namespace LinkedCutAux

/-! ### Operators on the spins in the coordinates of a cut -/

section Dictionary
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The words off `N`. -/
abbrev Out (N : Finset V) (q : ℕ) := (Nᶜ : Finset V) → Fin q

/-- The words on `N`. -/
abbrev Inn (N : Finset V) (q : ℕ) := N → Fin q

/-- The star isomorphism between the operators on `V` and the matrices on the words off `N` times the words
on `N`. -/
def toCut (N : Finset V) : Op V q ≃⋆ₐ[ℂ] Matrix (Out N q × Inn N q) (Out N q × Inn N q) ℂ :=
  StarAlgEquiv.ofAlgEquiv (reindexAlgEquiv ℂ ℂ (cutEquiv N).symm) fun A => by
    ext i j; rfl

variable {N : Finset V} {A B : Op V q}

theorem toCut_apply (N : Finset V) (A : Op V q) :
    toCut N A = A.submatrix (cutEquiv N) (cutEquiv N) := rfl

/-- An operator off `N` is `A ⊗ 1`. -/
theorem toCut_out (h : SupportedOn Nᶜ A) :
    toCut N A = restrict Nᶜ A ⊗ₖ (1 : Matrix (Inn N q) (Inn N q) ℂ) := by
  conv_lhs => rw [← embed_restrict h]
  exact submatrix_cutEquiv_embed_compl N _

/-- An operator on `N` is `1 ⊗ B`. -/
theorem toCut_inn (h : SupportedOn N A) :
    toCut N A = (1 : Matrix (Out N q) (Out N q) ℂ) ⊗ₖ restrict N A := by
  conv_lhs => rw [← embed_restrict h]
  exact submatrix_cutEquiv_embed N _

/-- The product of an operator off `N` and an operator on `N` is a Kronecker product. -/
theorem kron_toCut (hA : SupportedOn Nᶜ A) (hB : SupportedOn N B) :
    restrict Nᶜ A ⊗ₖ restrict N B = toCut N (A * B) := by
  rw [map_mul, toCut_out hA, toCut_inn hB, ← kron_eq]

theorem toCut_adj (A : Op V q) : toCut N Aᴴ = (toCut N A)ᴴ := map_star (toCut N) A

theorem norm_toCut (A : Op V q) : ‖toCut N A‖ = ‖A‖ := by
  refine le_antisymm (norm_submatrix_le A (cutEquiv N).injective (cutEquiv N).injective) ?_
  have h := norm_submatrix_le (toCut N A) (cutEquiv (q := q) N).symm.injective
    (cutEquiv (q := q) N).symm.injective
  have e : (toCut N A).submatrix (cutEquiv N).symm (cutEquiv N).symm = A := by
    rw [toCut_apply, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rwa [e] at h

theorem toCut_inj : toCut N A = toCut N B ↔ A = B := (toCut N).injective.eq_iff

theorem toCut_inv (A : Op V q) : toCut N A⁻¹ = (toCut N A)⁻¹ := by
  rw [toCut_apply, toCut_apply, inv_submatrix_equiv]

theorem toCut_isUnit : IsUnit (toCut N A) ↔ IsUnit A := by
  refine ⟨fun h => ?_, fun h => h.map (toCut N)⟩
  have h1 := h.map (toCut (q := q) N).symm
  rwa [StarAlgEquiv.symm_apply_apply] at h1

theorem toCut_commute : Commute (toCut N A) (toCut N B) ↔ Commute A B := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, toCut_inj]; rfl

theorem toCut_posSemidef : (toCut N A).PosSemidef ↔ A.PosSemidef := posSemidef_submatrix_equiv _

theorem toCut_hermitian : (toCut N A).IsHermitian ↔ A.IsHermitian := by
  rw [IsHermitian, ← toCut_adj, toCut_inj]; rfl

theorem toCut_posDef : (toCut N A).PosDef ↔ A.PosDef :=
  ⟨fun h => (toCut_posSemidef.mp h.posSemidef).posDef_iff_isUnit.mpr (toCut_isUnit.mp h.isUnit),
    fun h => (toCut_posSemidef.mpr h.posSemidef).posDef_iff_isUnit.mpr (toCut_isUnit.mpr h.isUnit)⟩

theorem toCut_le : toCut N A ≤ toCut N B ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff, ← map_sub, toCut_posSemidef]

theorem toCut_ex (c : ℂ) (A : Op V q) : toCut N (ex c A) = ex c (toCut N A) := by
  letI : NormedAlgebra ℚ (Op V q) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (Out N q × Inn N q) (Out N q × Inn N q) ℂ) := .restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (toCut (q := q) N)
    (LinearMap.continuous_of_finiteDimensional (toCut (q := q) N).toAlgEquiv.toLinearMap) (c • A)
  rw [map_smul] at h
  exact h

theorem toCut_gibbsRoot (A : Op V q) : toCut N (gibbsRoot A) = gibbsRoot (toCut N A) := toCut_ex _ A

theorem toCut_evo (H X : Op V q) (s : ℝ) : toCut N (evo H s X) = evo (toCut N H) s (toCut N X) := by
  change toCut N (ex _ _ * _ * ex _ _) = ex _ _ * _ * ex _ _
  rw [map_mul, map_mul, toCut_ex, toCut_ex]

/-- The partial trace over the inside. -/
theorem toCut_ptrace (A : Op V q) : toCut N (Transport.ptrace N A) =
    matPtrace2 (toCut N A) ⊗ₖ (1 : Matrix (Inn N q) (Inn N q) ℂ) := by
  rw [← embed_matPtrace2]
  exact submatrix_cutEquiv_embed_compl N _

/-! ### The operators on one side as matrices -/

variable {Z : Finset V}

theorem restrict_mul (hA : SupportedOn Z A) (B : Op V q) :
    restrict Z (A * B) = restrict Z A * restrict Z B := by
  conv_lhs => rw [← embed_restrict hA]
  exact restrict_embed_mul _ _

theorem restrict_hermitian (Z : Finset V) (h : A.IsHermitian) : (restrict Z A).IsHermitian := by
  rw [IsHermitian, ← restrict_conjTranspose, h.eq]

theorem restrict_unitary [NeZero q] (hA : SupportedOn Z A) (h : A ∈ unitary (Op V q)) :
    restrict Z A ∈ unitary (Matrix (Z → Fin q) (Z → Fin q) ℂ) :=
  embed_mem_unitary_iff.mp (by rwa [embed_restrict hA])

/-- An operator that commutes with everything off `Z` is supported on `Z`. -/
theorem supportedOn_of_commute (h : ∀ B : Op V q, SupportedOn Zᶜ B → Commute B A) :
    SupportedOn Z A := by
  have h1 := (supportedOn_compl_iff_commute (Z := Zᶜ) (A := A)).mpr fun U _ hU => (h U hU).symm
  rwa [compl_compl] at h1

theorem inv_op_eq (g : Gate V q) : g.op⁻¹ = g.inv := inv_eq_right_inv g.op_inv

theorem isUnit_op (g : Gate V q) : IsUnit g.op := isUnit_of_mul g.op_inv

theorem norm_toCut_op_inv (N : Finset V) (g : Gate V q) : ‖(toCut N g.op)⁻¹‖ = ‖g.inv‖ := by
  rw [← toCut_inv, norm_toCut, inv_op_eq]

end Dictionary

/-! ### Lemma 18 for operators of any size -/

/-- The logarithm that enters Lemma 18. -/
def polarLog (Λ Λ' T : ℝ) : ℝ := 1 + 2 * Λ + T + Real.log (1 + 2 * Λ' * (1 + Λ'))

/-- The bound of Lemma 18 for an operator of norm at most `1 + Λ'`, a Hamiltonian of norm at most `Λ'`, a
test with log cost `Λ`, and an error `ε` of the similarity up to the time `T`. -/
def polarErr (ε Λ Λ' T : ℝ) : ℝ :=
  polarConst * (2 * (ε + Real.exp (-T)) * polarLog Λ Λ' T + (1 + Λ') * ((4 * Λ + 1) * Real.exp (-T)))

section Scalar
variable {ε Λ Λ' T : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ')

theorem exp_neg_mul_exp (T : ℝ) : Real.exp (-T) * Real.exp T = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

include hT hΛ hΛ' in
theorem one_le_polarLog : 1 ≤ polarLog Λ Λ' T := by
  have h1 : 0 ≤ Real.log (1 + 2 * Λ' * (1 + Λ')) := Real.log_nonneg (by nlinarith)
  rw [polarLog]; linarith

include hΛ' in
/-- The logarithm absorbs the norms in the condition of Lemma 18. -/
theorem polarLog_spec (Λ T : ℝ) (hε : 0 ≤ ε) :
    4 * Real.exp (2 * Λ) * Λ' ≤
      2 * (ε + Real.exp (-T)) / (1 + Λ') * Real.exp (polarLog Λ Λ' T) := by
  have hβ : 0 < 1 + Λ' := by linarith
  have hpos : 0 < 1 + 2 * Λ' * (1 + Λ') := by nlinarith
  have e1 : Real.exp (polarLog Λ Λ' T) =
      Real.exp 1 * (Real.exp (2 * Λ) * Real.exp T * (1 + 2 * Λ' * (1 + Λ'))) := by
    rw [polarLog, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hpos]; ring
  have h1 : 2 * Real.exp (-T) / (1 + Λ') ≤ 2 * (ε + Real.exp (-T)) / (1 + Λ') :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : Real.exp (2 * Λ) * Real.exp T * (2 * Λ' * (1 + Λ')) ≤ Real.exp (polarLog Λ Λ' T) := by
    rw [e1]
    calc _ ≤ Real.exp (2 * Λ) * Real.exp T * (1 + 2 * Λ' * (1 + Λ')) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 * (Real.exp (2 * Λ) * Real.exp T * (1 + 2 * Λ' * (1 + Λ'))) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  calc 4 * Real.exp (2 * Λ) * Λ'
      = 2 * Real.exp (-T) / (1 + Λ') * (Real.exp (2 * Λ) * Real.exp T * (2 * Λ' * (1 + Λ'))) := by
        calc 4 * Real.exp (2 * Λ) * Λ' = 4 * Real.exp (2 * Λ) * Λ' * (Real.exp (-T) * Real.exp T) *
              ((1 + Λ') / (1 + Λ')) := by rw [exp_neg_mul_exp, div_self hβ.ne', mul_one, mul_one]
          _ = _ := by ring
    _ ≤ _ := mul_le_mul h1 h3 (by positivity) (div_nonneg (by have := Real.exp_pos (-T); linarith) hβ.le)

include hΛ in
theorem sech_le (T : ℝ) : 2 * Λ / Real.cosh T ≤ 4 * Λ * Real.exp (-T) := by
  rw [div_le_iff₀ (Real.cosh_pos T)]
  have h1 : Real.exp T / 2 ≤ Real.cosh T := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
  calc 2 * Λ = 4 * Λ * Real.exp (-T) * (Real.exp T / 2) := by
        linear_combination (-(2 : ℝ) * Λ) * exp_neg_mul_exp T
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Scalar

section Polar
variable {n m κ : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype κ]
  {Kr : κ → Matrix n m ℂ} {G Gi : Matrix n n ℂ} {R Ri J K b : Matrix m m ℂ} {ε Λ Λ' T : ℝ}

omit [DecidableEq n] [DecidableEq m] [Fintype κ] in
theorem unchanged_smul {B : Matrix n n ℂ} {o : Matrix m m ℂ} (h : Unchanged Kr B o) (c : ℂ) :
    Unchanged Kr (c • B) (c • o) := by
  constructor
  · intro a; rw [Matrix.smul_mul, Matrix.mul_smul, h.1]
  · intro a; rw [conjTranspose_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h.2]

theorem norm_scaled_le {A : Matrix n n ℂ} {a β : ℝ} (hβ : 0 < β) (hA : ‖A‖ ≤ a) :
    ‖((β⁻¹ : ℝ) : ℂ) • A‖ ≤ a / β := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hβ.le)

/-- The hypotheses of Lemma 18 for a multiple of `b` of norm at most one. -/
theorem polarTest_scaled (h : BoundaryTest Kr G Gi R Ri) (hJ : LogTest J K R Ri) (hc : b * R = R * b)
    (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) {β : ℝ} (hβ : 1 ≤ β) (hε1 : ε ≤ 1) (hcost : ‖R‖ * ‖Ri‖ ≤ Real.exp Λ)
    (hb1 : ‖b‖ ≤ β) {B : ℝ → Matrix n n ℂ} (hB : ∀ t, |t| ≤ T → Unchanged Kr (B t) (evo K t b))
    (hBh : ∀ t, |t| ≤ T → (B t)ᴴ = B t) (hB1 : ∀ t, |t| ≤ T → ‖B t‖ ≤ β)
    (hq : ∀ t, |t| ≤ T → ‖Gi * B t * G - B t‖ ≤ ε) :
    PolarTest J K R Ri (((β⁻¹ : ℝ) : ℂ) • b) T (2 * ε / β) Λ := by
  have hβ0 : 0 < β := by linarith
  have hone : β / β = 1 := div_self hβ0.ne'
  have hqs : ∀ t, |t| ≤ T → ‖Gi * (((β⁻¹ : ℝ) : ℂ) • B t) * G - ((β⁻¹ : ℝ) : ℂ) • B t‖ ≤
      2 * ε / β / 2 := fun t ht => by
    have e : Gi * (((β⁻¹ : ℝ) : ℂ) • B t) * G - ((β⁻¹ : ℝ) : ℂ) • B t =
        ((β⁻¹ : ℝ) : ℂ) • (Gi * B t * G - B t) := by
      rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    exact (norm_scaled_le hβ0 (hq t ht)).trans_eq (by ring)
  have hadj : ∀ t, |t| ≤ T → (((β⁻¹ : ℝ) : ℂ) • B t)ᴴ = ((β⁻¹ : ℝ) : ℂ) • B t := fun t ht => by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hBh t ht]
  refine h.polarTest hJ.hermJ hJ.hermK (by rw [← h.root]; exact hJ.rel)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, hc]) ((norm_scaled_le hβ0 hb1).trans_eq hone) hT hΛ
    ?_ hcost (O := fun t => ((β⁻¹ : ℝ) : ℂ) • B t)
    (fun t ht => by rw [evo_smul]; exact unchanged_smul (hB t ht) _)
    (fun t ht => (norm_scaled_le hβ0 (hB1 t ht)).trans_eq hone) hqs
    (fun t ht => by beta_reduce; rw [hadj t ht]; exact hqs t ht)
  rw [div_le_iff₀ hβ0]; linarith

/-- **Lemma 18 for operators of any size.** Let `b` be Hermitian and commute with the test. If the similarity
by `G` moves the evolution of `b` by at most `ε` up to the time `T`, then the polar unitary of the test nearly
commutes with `b`. Since `b` is Hermitian, the similarity by `(G†)⁻¹` is not needed. -/
theorem polar_fixed (h : BoundaryTest Kr G Gi R Ri) (hJ : LogTest J K R Ri) (hc : b * R = R * b)
    (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hε : 0 ≤ ε) (hε1 : ε + Real.exp (-T) ≤ 1)
    (hcosh : 4 * Λ ≤ Real.cosh T) (hcost : ‖R‖ * ‖Ri‖ ≤ Real.exp (2 * Λ)) (hK : ‖K‖ ≤ Λ')
    (hb1 : ‖b‖ ≤ 1 + Λ') {B : ℝ → Matrix n n ℂ} (hB : ∀ t, |t| ≤ T → Unchanged Kr (B t) (evo K t b))
    (hBh : ∀ t, |t| ≤ T → (B t)ᴴ = B t) (hB1 : ∀ t, |t| ≤ T → ‖B t‖ ≤ 1 + Λ')
    (hq : ∀ t, |t| ≤ T → ‖Gi * B t * G - B t‖ ≤ ε) :
    ‖polarU J K R * b * (polarU J K R)ᴴ - b‖ ≤ polarErr ε Λ Λ' T := by
  have hβ : 0 < 1 + Λ' := by linarith
  have hET := Real.exp_pos (-T)
  have test := polarTest_scaled h hJ hc hT (Λ := 2 * Λ) (by linarith) (β := 1 + Λ') (by linarith) hε1
    hcost hb1 hB hBh hB1 (fun t ht => (hq t ht).trans (by linarith))
  have hδ0 : 0 < 2 * (ε + Real.exp (-T)) / (1 + Λ') := div_pos (by linarith) hβ
  have key := (polar_log_local test hδ0 (by linarith) (one_le_polarLog (by linarith) hΛ hΛ')
    ((mul_le_mul_of_nonneg_left hK (by positivity)).trans (polarLog_spec hΛ' Λ T hε))).1
  have e : polarU J K R * b * (polarU J K R)ᴴ - b = ((1 + Λ' : ℝ) : ℂ) •
      (polarU J K R * ((((1 + Λ')⁻¹ : ℝ) : ℂ) • b) * (polarU J K R)ᴴ - (((1 + Λ')⁻¹ : ℝ) : ℂ) • b) := by
    have h1 : ((1 + Λ' : ℝ) : ℂ) * (((1 + Λ')⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hβ.ne', Complex.ofReal_one]
    rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, h1, one_smul, one_smul]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  refine (mul_le_mul_of_nonneg_left key hβ.le).trans ?_
  have hd : (1 + Λ') * (2 * (ε + Real.exp (-T)) / (1 + Λ') * polarLog Λ Λ' T) =
      2 * (ε + Real.exp (-T)) * polarLog Λ Λ' T := by field_simp
  have hp := polarConst_pos
  rw [polarErr]
  calc _ = polarConst * ((1 + Λ') * (2 * (ε + Real.exp (-T)) / (1 + Λ') * polarLog Λ Λ' T) +
        (1 + Λ') * (2 * Λ / Real.cosh T + Real.exp (-T))) := by ring
    _ ≤ _ := by
        rw [hd]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ.le)) hp.le
        linarith [sech_le hΛ T]

/-- An operator near `B` nearly commutes with a contraction if `B` does. -/
theorem commutator_near {A B Y : Matrix n n ℂ} {a b : ℝ} (hY : ‖Y‖ ≤ 1) (h1 : ‖A - B‖ ≤ a)
    (h2 : ‖B * Y - Y * B‖ ≤ b) : ‖A * Y - Y * A‖ ≤ 2 * a + b := by
  have e : A * Y - Y * A = (A - B) * Y - Y * (A - B) + (B * Y - Y * B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  rw [e]
  calc _ ≤ ‖(A - B) * Y‖ + ‖Y * (A - B)‖ + ‖B * Y - Y * B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖A - B‖ * ‖Y‖ + ‖Y‖ * ‖A - B‖ + ‖B * Y - Y * B‖ := by gcongr <;> exact norm_mul_le _ _
    _ ≤ a * 1 + 1 * a + b := by gcongr
    _ = _ := by ring

/-- The log cost of the square root of a boundary test. -/
theorem cost_test (h : BoundaryTest Kr G Gi R Ri) (h1 : ∑ a, (Kr a)ᴴ * Kr a = 1) (g1 : ‖G‖ ≤ Real.exp Λ)
    (g2 : ‖Gi‖ ≤ Real.exp Λ) : ‖R‖ * ‖Ri‖ ≤ Real.exp (2 * Λ) := by
  classical
  obtain ⟨n1, n2⟩ := root_norm_le h h1
  rw [two_mul, Real.exp_add]
  exact mul_le_mul (n1.trans g1) (n2.trans g2) (norm_nonneg _) (Real.exp_pos _).le

end Polar

/-! ### The size of the errors -/

/-- The error in the hypotheses of `linked_operations`. -/
def bandErr (ε Λ Λ' T : ℝ) : ℝ := T * (10 * ε + polarErr ε Λ Λ' T)

section Errors
variable {ε Λ Λ' T : ℝ} (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hε : 0 ≤ ε)

include hT hΛ hΛ' in
theorem polarLog_le : polarLog Λ Λ' T ≤ 2 * ((1 + Λ) * (1 + T) * (1 + Real.log (1 + Λ'))) := by
  have hb : 0 < 1 + Λ' := by linarith
  have hl : 0 ≤ Real.log (1 + Λ') := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + 2 * Λ' * (1 + Λ')) ≤ 1 + 2 * Real.log (1 + Λ') := by
    have h2 : 1 + 2 * Λ' * (1 + Λ') ≤ 2 * (1 + Λ') ^ 2 := by nlinarith
    calc Real.log (1 + 2 * Λ' * (1 + Λ')) ≤ Real.log (2 * (1 + Λ') ^ 2) :=
          Real.log_le_log (by nlinarith) h2
      _ = Real.log 2 + 2 * Real.log (1 + Λ') := by
          rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hb.ne'), Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  rw [polarLog]
  set l := Real.log (1 + Λ')
  have h3 : (1 + Λ) * (1 + T) * (1 + l) =
      1 + Λ + T + l + (Λ * T + Λ * l + T * l + Λ * T * l) := by ring
  have h4 : 0 ≤ Λ * T + Λ * l + T * l + Λ * T * l := by positivity
  linarith

include hT hΛ hΛ' hε in
theorem polarErr_nonneg : 0 ≤ polarErr ε Λ Λ' T := by
  have h1 := one_le_polarLog hT hΛ hΛ'
  have h2 := polarConst_pos
  have h3 := Real.exp_pos (-T)
  have h4 : 0 ≤ 2 * (ε + Real.exp (-T)) * polarLog Λ Λ' T := by positivity
  unfold polarErr
  positivity

include hΛ' in
theorem log_one_add_bounds : 0 ≤ Real.log (1 + Λ') ∧ Real.log (1 + Λ') ≤ Λ' := by
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Λ' by linarith)
  linarith

include hT hΛ hΛ' hε in
/-- The size of the error of Lemma 18. -/
theorem polarErr_le : polarErr ε Λ Λ' T ≤ polarConst * (8 * ((1 + Λ) * (1 + T) *
    ((1 + Real.log (1 + Λ')) * ε + (1 + Λ') * Real.exp (-T)))) := by
  have hx := Real.exp_pos (-T)
  obtain ⟨hl, hl'⟩ := log_one_add_bounds hΛ'
  have h1 := polarLog_le hT hΛ hΛ'
  rw [polarErr]
  refine mul_le_mul_of_nonneg_left ?_ polarConst_pos.le
  set l := Real.log (1 + Λ')
  set x := Real.exp (-T)
  set A := (1 + Λ) * (1 + T) with hA
  have hA0 : 0 ≤ A := by positivity
  have h2 : 2 * (ε + x) * polarLog Λ Λ' T ≤ 4 * (A * (1 + l)) * ε + 4 * (A * (1 + Λ')) * x := by
    calc 2 * (ε + x) * polarLog Λ Λ' T ≤ 2 * (ε + x) * (2 * (A * (1 + l))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (A * (1 + l)) * ε + 4 * (A * (1 + l)) * x := by ring
      _ ≤ _ := by gcongr
  have h3 : (1 + Λ') * ((4 * Λ + 1) * x) ≤ 4 * (A * (1 + Λ')) * x := by
    have h4 : 4 * Λ + 1 ≤ 4 * A := by
      have h5 : A = 1 + Λ + T + Λ * T := by rw [hA]; ring
      have h6 : 0 ≤ Λ * T := mul_nonneg hΛ hT
      linarith
    calc (1 + Λ') * ((4 * Λ + 1) * x) ≤ (1 + Λ') * ((4 * A) * x) := by gcongr
      _ = _ := by ring
  have h5 : 0 ≤ A * (1 + l) * ε := by positivity
  calc _ ≤ 4 * (A * (1 + l)) * ε + 4 * (A * (1 + Λ')) * x + 4 * (A * (1 + Λ')) * x := add_le_add h2 h3
    _ ≤ 8 * (A * (1 + l) * ε) + 8 * (A * (1 + Λ') * x) := by linarith
    _ = _ := by ring

theorem linkedConst_ge : 10 ^ 4 ≤ linkedConst := by
  have := polarConst_pos
  rw [linkedConst]; linarith

include hT hΛ hΛ' hε in
/-- The final error dominates the error of `linked_operations`. -/
theorem bandErr_le : 1000 * (bandErr ε Λ Λ' T * (1 + Λ)) ≤ linkedErr ε Λ Λ' T := by
  have hp := polarConst_pos
  have hx := Real.exp_pos (-T)
  obtain ⟨hl, -⟩ := log_one_add_bounds hΛ'
  have h1 := polarErr_le hT hΛ hΛ' hε
  rw [bandErr, linkedErr, linkedConst]
  set l := Real.log (1 + Λ')
  set x := Real.exp (-T)
  set S := (1 + l) * ε + (1 + Λ') * x with hS
  have hS0 : 0 ≤ S := by positivity
  set A := (1 + Λ) * (1 + T) with hA
  have hA0 : 0 ≤ A := by positivity
  have h2 : ε ≤ A * S := by
    have a1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have a2 : S = ε + (l * ε + (1 + Λ') * x) := by rw [hS]; ring
    have a3 : 0 ≤ l * ε + (1 + Λ') * x := by positivity
    calc ε ≤ S := by linarith
      _ = 1 * S := (one_mul _).symm
      _ ≤ A * S := mul_le_mul_of_nonneg_right a1 hS0
  have h3 : 10 * ε + polarErr ε Λ Λ' T ≤ (10 + 8 * polarConst) * (A * S) := by
    calc _ ≤ 10 * (A * S) + polarConst * (8 * (A * S)) := add_le_add (by linarith) h1
      _ = _ := by ring
  have h4 : 0 ≤ A * S := by positivity
  calc 1000 * (T * (10 * ε + polarErr ε Λ Λ' T) * (1 + Λ))
      ≤ 1000 * ((1 + T) * ((10 + 8 * polarConst) * (A * S)) * (1 + Λ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by linarith)) (by norm_num)
        exact mul_le_mul (by linarith) h3 (add_nonneg (by linarith) (polarErr_nonneg hT hΛ hΛ' hε))
          (by linarith)
    _ = (1000 * (10 + 8 * polarConst)) * (((1 + Λ) ^ 2 * (1 + T) ^ 2) * S) := by rw [hA]; ring
    _ ≤ (10 ^ 4 * (1 + polarConst)) * (((1 + Λ) ^ 2 * (1 + T) ^ 2) * S) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

include hT hΛ hΛ' hε in
/-- Consequences of a small final error. -/
theorem small_of_linkedErr (h : linkedErr ε Λ Λ' T ≤ 1) : ε + Real.exp (-T) ≤ 1 / 10 ^ 4 := by
  have hc := linkedConst_ge
  have hx := Real.exp_pos (-T)
  obtain ⟨hl, -⟩ := log_one_add_bounds hΛ'
  rw [linkedErr] at h
  set l := Real.log (1 + Λ')
  set x := Real.exp (-T)
  have h1 : ε + x ≤ (1 + l) * ε + (1 + Λ') * x := by
    have a1 : 0 ≤ l * ε + Λ' * x := by positivity
    linarith
  have h2 : 1 ≤ (1 + Λ) ^ 2 * (1 + T) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have h3 : 10 ^ 4 * (ε + x) ≤ 1 := by
    refine le_trans ?_ h
    calc 10 ^ 4 * (ε + x) = 10 ^ 4 * 1 * (ε + x) := by ring
      _ ≤ linkedConst * ((1 + Λ) ^ 2 * (1 + T) ^ 2) * ((1 + l) * ε + (1 + Λ') * x) := by gcongr
  rw [le_div_iff₀ (by norm_num)]; linarith

end Errors

end LinkedCutAux

open LinkedCutAux

theorem linkedErr_nonneg {ε Λ Λ' T : ℝ} (hΛ' : 0 ≤ Λ') (hε : 0 ≤ ε) : 0 ≤ linkedErr ε Λ Λ' T := by
  have h1 := linkedConst_ge
  have h2 := (log_one_add_bounds hΛ').1
  have h3 : 0 ≤ linkedConst := by linarith
  unfold linkedErr; positivity

/-- The error increases with `ε`, `Λ` and `Λ'`. -/
theorem linkedErr_mono {ε ε₁ Λ Λ₁ Λ' Λ₁' : ℝ} (T : ℝ) (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (h1 : ε ≤ ε₁)
    (h2 : Λ ≤ Λ₁) (h3 : Λ' ≤ Λ₁') : linkedErr ε Λ Λ' T ≤ linkedErr ε₁ Λ₁ Λ₁' T := by
  have c0 : 0 ≤ linkedConst := by linarith [linkedConst_ge]
  have l0 := (log_one_add_bounds hΛ').1
  have l1 : Real.log (1 + Λ') ≤ Real.log (1 + Λ₁') := Real.log_le_log (by linarith) (by linarith)
  have l2 : 0 ≤ 1 + Real.log (1 + Λ₁') := by linarith
  unfold linkedErr
  gcongr

/-- A simpler bound, without the logarithm. -/
theorem linkedErr_le {ε Λ Λ' T : ℝ} (hΛ' : 0 ≤ Λ') (hε : 0 ≤ ε) : linkedErr ε Λ Λ' T ≤
    linkedConst * ((1 + Λ) ^ 2 * (1 + T) ^ 2) * ((1 + Λ') * (ε + Real.exp (-T))) := by
  have c0 : 0 ≤ linkedConst := by linarith [linkedConst_ge]
  have l1 := (log_one_add_bounds hΛ').2
  rw [linkedErr, mul_add (1 + Λ')]
  gcongr

end GibbsDepth
