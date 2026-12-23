import GibbsDepth.SeparatedSigns
import GibbsDepth.PureEnsemble
import GibbsDepth.GramMatch
import GibbsDepth.OneAngle
import GibbsDepth.GateCalculus
import GibbsDepth.Transport

/-!
# Section 11.4: the algebra of the assembly

Proposition 8 turns estimates at isolated cuts into an exact positive resolution on the original spins.
This file has the matrix identities and the norm bounds of its proof. They are stated for arbitrary finite
regions. The geometry of the mesh enters only as hypotheses on supports.

**Positive regrouping.**
* `positive_regrouping`, `positive_regrouping_edges`: Lemma 14 for matrices with Eqs. (237) and (238). A
  product of operators `T i` close to positive references `S i` is a positive combination of products in
  which every register outside separated groups carries `F S i F†` with a weak change `F`.
* `pull_out_congruences`: the changes `F` come out of the product as one layer of weak gates.
* `change_reference`, `exact_replacement_list`: Eqs. (237) and (235) for simultaneous cuts.

**Insertion of a fresh inside.**
* `exists_insertion`: Eqs. (239)–(241) with a register to be discarded and one mixed spin (Lemma 16). The
  special cases are `exists_insertion_no_spin`, `exists_insertion_no_garbage`, `exists_insertion_vectors`.
* `exists_gates_of_isometry`, `exists_gates_of_isometry_mixed`: a near-isometry that fills blank sites of a
  patch is a unitary gate followed by a weak gate on the patch.
* `exists_insertion_gates`: both steps together on the original spins. The hypotheses are collected in the
  structure `InsertionPatch`. `exists_insertion_row` does this on disjoint patches in parallel, which is
  one row of the table in Section 11.4, and `sum_conj_input` composes two rows.

**Sources.**
* `ptrace_amplitude`: Eqs. (220) and (221), the outside weight as a partial trace.
* `exists_source`, `exists_sources`: positive operators on disjoint patches are positive combinations of one
  layer of unitary gates applied to a basis state. `productOp_input` is the input of a branch.

Conventions. `Insertion.blank D a` is the projector `|a⟩⟨a|` on the sites of `D`, with the identity on the
other sites. For an operator `X` off `D` the product `X * blank D a` is the input `X ⊗ |a⟩⟨a|_D`.
`Transport.ptrace Z` is the partial trace over `Z` with the identity put back there. Gates, their size
`‖B - 1‖ + ‖B⁻¹ - 1‖` and their ordered products `gprod` are those of `Gates.lean`, and `suppUnion P L` is
the union of the regions `P i` over the list `L`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace Insertion

/-! ### Order and quadratic forms -/

section Order
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem posSemidef_iff_quad {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ v, 0 ≤ quad A v := by
  refine ⟨fun h v => h.re_dotProduct_nonneg v, fun h => ?_⟩
  refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
  have := h (eigvec hA i)
  rwa [quad_eigvec] at this

theorem le_iff_quad {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ v, quad A v ≤ quad B v := by
  rw [Matrix.le_iff, posSemidef_iff_quad (hB.sub hA)]
  simp only [quad_sub, sub_nonneg]

theorem quad_mono {A B : Matrix n n ℂ} (h : A ≤ B) (v : n → ℂ) : quad A v ≤ quad B v := by
  have := (Matrix.le_iff.mp h).re_dotProduct_nonneg v
  change 0 ≤ quad (B - A) v at this
  rw [quad_sub] at this
  linarith

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq n] in
theorem quad_mul_of_eigen {H X : Matrix n n ℂ} (hH : H.IsHermitian) {v : n → ℂ} {c : ℝ}
    (hv : H *ᵥ v = (c : ℂ) • v) : quad (H * X) v = c * quad X v := by
  have h1 : star v ᵥ* H = (c : ℂ) • star v := by
    have := congrArg star hv
    rwa [star_mulVec, hH.eq, star_smul, Complex.star_def, Complex.conj_ofReal] at this
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, h1, smul_dotProduct, smul_eq_mul,
    Complex.re_ofReal_mul, quad]

omit [DecidableEq n] in
theorem quad_mul_eigen {H X : Matrix n n ℂ} {v : n → ℂ} {c : ℝ}
    (hv : H *ᵥ v = (c : ℂ) • v) : quad (X * H) v = c * quad X v := by
  rw [quad, ← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, quad]

/-- Operator monotonicity of the square root: `A² ≤ B²` implies `A ≤ B`. -/
theorem le_of_sq_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A + B).PosDef) (h : A * A ≤ B * B) : A ≤ B := by
  have hH : (B - A).IsHermitian := hB.sub hA
  rw [Matrix.le_iff, hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hH.eigenvalues i
  have hv := mulVec_eigvec hH i
  have hv1 := vnorm_eigvec hH i
  generalize eigvec hH i = v at hv hv1
  have h1 : 0 < quad (A + B) v := by
    refine hAB.re_dotProduct_pos fun h0 => ?_
    rw [h0, vnorm_zero] at hv1
    exact zero_ne_one hv1
  have h2 := quad_mono h v
  have e : B * B = A * A + ((B - A) * B + A * (B - A)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e, quad_add, quad_add, quad_mul_of_eigen hH hv, quad_mul_eigen hv] at h2
  rw [quad_add] at h1
  by_contra hneg
  push Not at hneg
  nlinarith

omit [DecidableEq n] in
theorem conj_le_conj {m : Type*} [Fintype m] {A B : Matrix n n ℂ} (h : A ≤ B)
    (X : Matrix m n ℂ) : X * A * Xᴴ ≤ X * B * Xᴴ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same X

/-- **Eq. (238).** If `(1 - ζ) S ≤ Y ≤ (1 + ζ) S` with `ζ ≤ 1/2` then `Y = F S F†` for a matrix `F` within
`ζ` of the identity. Its inverse obeys the same bound, which the paper does not display. Here
`F = S^{-1/2} (S^{1/2} Y S^{1/2})^{1/2} S^{-1/2}` is Hermitian. No bound on the condition number of `S` is
needed. -/
theorem exists_congruence {S Y : Matrix n n ℂ} (hS : S.PosDef) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 2)
    (hlow : ((1 - ζ : ℝ) : ℂ) • S ≤ Y) (hup : Y ≤ ((1 + ζ : ℝ) : ℂ) • S) :
    ∃ F Fi : Matrix n n ℂ, Fᴴ = F ∧ F * Fi = 1 ∧ Fi * F = 1 ∧ Y = F * S * F ∧
      ‖F - 1‖ ≤ ζ ∧ ‖Fi - 1‖ ≤ ζ := by
  have hpos := hS.eigenvalues_pos
  have hsqrt : ∀ i, √(hS.1.eigenvalues i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hpos i)).ne'
  -- the square root of `S` and its inverse
  obtain ⟨r, ri, hr, hri, hrr, hrri, hrir⟩ : ∃ r ri : Matrix n n ℂ, rᴴ = r ∧ riᴴ = ri ∧ r * r = S ∧
      r * ri = 1 ∧ ri * r = 1 := by
    refine ⟨hermFn hS.1 Real.sqrt, hermFn hS.1 fun x => (√x)⁻¹, (hermFn_isHermitian _ _).eq,
      (hermFn_isHermitian _ _).eq, ?_, ?_, ?_⟩
    · rw [hermFn_mul]
      conv_rhs => rw [← hermFn_eq_spectral hS.1]
      exact hermFn_congr_eig hS.1 fun i => Real.mul_self_sqrt (hpos i).le
    · rw [hermFn_mul]
      exact hermFn_eq_one_of_forall _ fun i => mul_inv_cancel₀ (hsqrt i)
    · rw [hermFn_mul]
      exact hermFn_eq_one_of_forall _ fun i => inv_mul_cancel₀ (hsqrt i)
  have hSr : r * S * r = S * S := by rw [← hrr]; simp only [Matrix.mul_assoc]
  have hriS : ri * S * ri = 1 := by
    rw [← hrr]
    calc ri * (r * r) * ri = (ri * r) * (r * ri) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hrri, hrir, Matrix.one_mul]
  -- `Y` is positive
  have hY : Y.PosSemidef := by
    have h2 : (((1 - ζ : ℝ) : ℂ) • S).PosSemidef :=
      hS.posSemidef.smul (Complex.zero_le_real.mpr (by linarith))
    have := (Matrix.le_iff.mp hlow).add h2
    rwa [sub_add_cancel] at this
  have hK : (r * Y * r).PosSemidef := by
    have := hY.mul_mul_conjTranspose_same r
    rwa [hr] at this
  -- the square root of `r Y r`
  obtain ⟨k, hk, hkk⟩ : ∃ k : Matrix n n ℂ, k.PosSemidef ∧ k * k = r * Y * r := by
    refine ⟨hermFn hK.1 Real.sqrt, hermFn_posSemidef _ fun i => Real.sqrt_nonneg _, ?_⟩
    rw [hermFn_mul]
    conv_rhs => rw [← hermFn_eq_spectral hK.1]
    exact hermFn_congr_eig hK.1 fun i => Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
  have hsq : ∀ {c : ℝ}, 0 ≤ c → (((√c : ℝ) : ℂ) • S) * (((√c : ℝ) : ℂ) • S) =
      r * ((c : ℂ) • S) * r := by
    intro c hc
    rw [smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Matrix.mul_smul,
      Matrix.smul_mul, hSr]
  have hposdef : ∀ {c : ℝ}, 0 < c → ((((√c : ℝ) : ℂ) • S)).PosDef := fun hc =>
    hS.smul (Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr hc))
  have hconj : ∀ {A B : Matrix n n ℂ}, A ≤ B → r * A * r ≤ r * B * r := fun h => by
    have := conj_le_conj h r
    rwa [hr] at this
  have hconj' : ∀ {A B : Matrix n n ℂ}, A ≤ B → ri * A * ri ≤ ri * B * ri := fun h => by
    have := conj_le_conj h ri
    rwa [hri] at this
  have hc1 : (0 : ℝ) < 1 - ζ := by linarith
  have hc2 : (0 : ℝ) < 1 + ζ := by linarith
  have hk1 : ((√(1 - ζ) : ℝ) : ℂ) • S ≤ k := by
    refine le_of_sq_le (hposdef hc1).1 hk.1 ((hposdef hc1).add_posSemidef hk) ?_
    rw [hsq hc1.le, hkk]
    exact hconj hlow
  have hk2 : k ≤ ((√(1 + ζ) : ℝ) : ℂ) • S := by
    refine le_of_sq_le hk.1 (hposdef hc2).1 ((hposdef hc2).posSemidef_add hk) ?_
    rw [hsq hc2.le, hkk]
    exact hconj hup
  -- the matrix `F`
  set F := ri * k * ri with hF
  have hFh : F.IsHermitian := by
    have := hk.mul_mul_conjTranspose_same ri
    rw [hri] at this
    exact this.1
  have hF1 : ((√(1 - ζ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ F := by
    have := hconj' hk1
    rwa [Matrix.mul_smul, Matrix.smul_mul, hriS] at this
  have hF2 : F ≤ ((√(1 + ζ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have := hconj' hk2
    rwa [Matrix.mul_smul, Matrix.smul_mul, hriS] at this
  have hspec : ∀ i, √(1 - ζ) ≤ hFh.eigenvalues i ∧ hFh.eigenvalues i ≤ √(1 + ζ) := by
    intro i
    have h2 := quad_mono hF1 (eigvec hFh i)
    have h3 := quad_mono hF2 (eigvec hFh i)
    rw [quad_real_smul, quad_one, vnorm_eigvec, quad_eigvec] at h2 h3
    constructor <;> linarith
  have hscalar : ∀ i, 0 < hFh.eigenvalues i ∧ |hFh.eigenvalues i - 1| ≤ ζ ∧
      |(hFh.eigenvalues i)⁻¹ - 1| ≤ ζ := by
    intro i
    obtain ⟨h2, h3⟩ := hspec i
    generalize hFh.eigenvalues i = x at h2 h3
    have h4 : 0 < √(1 - ζ) := Real.sqrt_pos.mpr hc1
    have hx : 0 < x := h4.trans_le h2
    have h5 : 1 - ζ ≤ √(1 - ζ) := by
      have := Real.mul_self_sqrt hc1.le
      have h6 : √(1 - ζ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      nlinarith
    have h6 : 1 - ζ ≤ x * x := by
      have := Real.mul_self_sqrt hc1.le
      nlinarith
    have h7 : x * x ≤ 1 + ζ := by
      have := Real.mul_self_sqrt hc2.le
      nlinarith [Real.sqrt_nonneg (1 + ζ)]
    have h8 : |x - 1| * (x + 1) ≤ ζ := by
      have e : |x - 1| * (x + 1) = |x * x - 1| := by
        rw [show x * x - 1 = (x - 1) * (x + 1) by ring, abs_mul, abs_of_pos (a := x + 1) (by linarith)]
      rw [e, abs_le]
      constructor <;> linarith
    refine ⟨hx, ?_, ?_⟩
    · nlinarith [abs_nonneg (x - 1)]
    · have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hx), ← div_eq_mul_inv, div_le_iff₀ hx]
      have h9 : 1 ≤ x * (x + 1) := by nlinarith
      have h10 : |x - 1| * 1 ≤ |x - 1| * (x * (x + 1)) :=
        mul_le_mul_of_nonneg_left h9 (abs_nonneg _)
      nlinarith
  refine ⟨F, hermFn hFh fun x => x⁻¹, hFh.eq, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [show ∀ M : Matrix n n ℂ, F * M = hermFn hFh id * M from
      fun M => by rw [hermFn_eq_spectral]]
    rw [hermFn_mul]
    exact hermFn_eq_one_of_forall _ fun i => mul_inv_cancel₀ (hscalar i).1.ne'
  · conv_lhs => rw [show ∀ M : Matrix n n ℂ, M * F = M * hermFn hFh id from
      fun M => by rw [hermFn_eq_spectral]]
    rw [hermFn_mul]
    exact hermFn_eq_one_of_forall _ fun i => inv_mul_cancel₀ (hscalar i).1.ne'
  · calc Y = (ri * r) * Y * (r * ri) := by rw [hrri, hrir, Matrix.one_mul, Matrix.mul_one]
      _ = ri * (k * k) * ri := by rw [hkk]; simp only [Matrix.mul_assoc]
      _ = ri * k * ((ri * r) * (r * ri)) * k * ri := by
          rw [hrri, hrir, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F * S * F := by rw [hF, ← hrr]; simp only [Matrix.mul_assoc]
  · have e : F - 1 = hermFn hFh fun x => x - 1 := by
      rw [hermFn_sub hFh (fun x => x) fun _ => 1, hermFn_one]
      congr 1
      exact (hermFn_eq_spectral hFh).symm
    rw [e]
    exact norm_hermFn_le hFh h0 fun i => (hscalar i).2.1
  · have e : (hermFn hFh fun x => x⁻¹) - 1 = hermFn hFh fun x => x⁻¹ - 1 := by
      rw [hermFn_sub hFh (fun x => x⁻¹) fun _ => 1, hermFn_one]
    rw [e]
    exact norm_hermFn_le hFh h0 fun i => (hscalar i).2.2

/-- A Hermitian matrix between `-S` and `S`, with a coefficient at most `ζ`, changes `S` by the
relative amount `ζ` at most. -/
theorem band_le {S D : Matrix n n ℂ} (hS : S.PosSemidef) (h1 : -S ≤ D) (h2 : D ≤ S) {t ζ : ℝ}
    (ht : |t| ≤ ζ) : ((1 - ζ : ℝ) : ℂ) • S ≤ S + (t : ℂ) • D ∧
      S + (t : ℂ) • D ≤ ((1 + ζ : ℝ) : ℂ) • S := by
  have hD : D.IsHermitian := by
    have := (Matrix.le_iff.mp h2).1
    have h3 := hS.1.sub this
    rwa [sub_sub_cancel] at h3
  have hY : (S + (t : ℂ) • D).IsHermitian := hS.1.add (isHermitian_real_smul hD t)
  rw [le_iff_quad (isHermitian_real_smul hS.1 _) hY, le_iff_quad hY (isHermitian_real_smul hS.1 _),
    ← forall_and]
  intro v
  have h3 := quad_mono h1 v
  have h4 := quad_mono h2 v
  have h5 : quad (-S) v = -quad S v := by
    have := quad_real_smul (-1) S v
    simpa using this
  rw [h5] at h3
  rw [quad_add, quad_real_smul, quad_real_smul, quad_real_smul]
  have h6 : |quad D v| ≤ quad S v := abs_le.mpr ⟨h3, h4⟩
  have h7 : |t * quad D v| ≤ ζ * quad S v := by
    rw [abs_mul]
    exact mul_le_mul ht h6 (abs_nonneg _) ((abs_nonneg _).trans ht)
  obtain ⟨h8, h9⟩ := abs_le.mp h7
  constructor <;> linarith

end Order

/-! ### Regrouping an ordered product -/

section Product
variable {I E : Type*} [Ring E] [Algebra ℂ E] {n : ℕ} {w : Fin n → ℝ} {t : Fin n → I → ℝ}
  {ε : I → ℝ}

/-- The moments of Lemma 14 regroup an ordered product of the factors `S i + ε i D i`. The set `A`
collects the factors that were expanded before. -/
theorem prod_eq_sum [DecidableEq I] (h : ∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ i ∈ A, ε i)
    (S D : I → E) (L : List I) : L.Nodup → ∀ A : Finset I, (∀ i ∈ L, i ∉ A) →
    ((∏ i ∈ A, ε i : ℝ) : ℂ) • (L.map fun i => S i + (ε i : ℂ) • D i).prod =
      ∑ j, ((w j * ∏ i ∈ A, t j i : ℝ) : ℂ) • (L.map fun i => S i + (t j i : ℂ) • D i).prod := by
  induction L with
  | nil =>
    intro _ A _
    simp only [List.map_nil, List.prod_nil]
    rw [← sum_smul, ← Complex.ofReal_sum, h]
  | cons i L ih =>
    intro hL A hA
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    have hiA : i ∉ A := hA i (List.mem_cons_self ..)
    have h1 := ih hL A fun k hk => hA k (List.mem_cons_of_mem _ hk)
    have h2 := ih hL (insert i A) fun k hk => by
      rw [mem_insert, not_or]
      exact ⟨fun e => hi (e ▸ hk), hA k (List.mem_cons_of_mem _ hk)⟩
    simp only [List.map_cons, List.prod_cons]
    calc ((∏ k ∈ A, ε k : ℝ) : ℂ) • ((S i + (ε i : ℂ) • D i) *
          (L.map fun i => S i + (ε i : ℂ) • D i).prod)
        = S i * (((∏ k ∈ A, ε k : ℝ) : ℂ) • (L.map fun i => S i + (ε i : ℂ) • D i).prod) +
          D i * (((∏ k ∈ insert i A, ε k : ℝ) : ℂ) •
            (L.map fun i => S i + (ε i : ℂ) • D i).prod) := by
          rw [prod_insert hiA, add_mul, smul_add, smul_mul_assoc, smul_smul, mul_smul_comm,
            mul_smul_comm]
          congr 2
          push_cast; ring
      _ = _ := by
          rw [h1, h2, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [prod_insert hiA, add_mul, smul_add, smul_mul_assoc, smul_smul, mul_smul_comm,
            mul_smul_comm]
          congr 2
          push_cast; ring

end Product

/-! ### Registers on disjoint supports -/

section Spins
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem isUnit_restrict [NeZero q] {Z : Finset V} {S : Op V q} (hS : IsUnit S)
    (hSZ : SupportedOn Z S) : IsUnit (restrict Z S) := by
  obtain ⟨u, rfl⟩ := hS
  have h : restrict Z (u : Op V q) * restrict Z ((u⁻¹ : (Op V q)ˣ) : Op V q) = 1 := by
    rw [← restrict_embed_mul, embed_restrict hSZ, Units.mul_inv, restrict_one]
  exact IsUnit.of_mul_eq_one _ h

theorem posDef_restrict [NeZero q] {Z : Finset V} {S : Op V q} (hS : S.PosDef)
    (hSZ : SupportedOn Z S) : (restrict Z S).PosDef :=
  (restrict_posSemidef Z hS.posSemidef).posDef_iff_isUnit.mpr (isUnit_restrict hS.isUnit hSZ)

theorem restrict_mono (Z : Finset V) {A B : Op V q} (h : A ≤ B) : restrict Z A ≤ restrict Z B := by
  rw [Matrix.le_iff, ← map_sub]
  exact restrict_posSemidef Z (Matrix.le_iff.mp h)

/-- An invertible matrix on the words of a region, as a gate. -/
theorem exists_gate_embed (Z : Finset V) {F Fi : Matrix (Z → Fin q) (Z → Fin q) ℂ} (h : F * Fi = 1) :
    ∃ g : Gate V q, g.supp = Z ∧ g.op = embed Z F ∧ g.size ≤ ‖F - 1‖ + ‖Fi - 1‖ := by
  have h1 : ∀ M : Matrix (Z → Fin q) (Z → Fin q) ℂ, ‖embed Z M - 1‖ ≤ ‖M - 1‖ := fun M => by
    rw [← map_one (embed Z), ← map_sub]
    exact norm_embed_le _
  exact ⟨Gate.ofMulEqOne Z (embed Z F) (embed Z Fi) (supportedOn_embed _ _)
    (by rw [← map_mul, h, map_one]), rfl, rfl, add_le_add (h1 F) (h1 Fi)⟩

/-- Eq. (238) for operators on a region: `Y = F S F†` with `F` on the same region. -/
theorem exists_gate_congruence [NeZero q] {Z : Finset V} {S Y : Op V q} (hS : S.PosDef)
    (hSZ : SupportedOn Z S) (hYZ : SupportedOn Z Y) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 2)
    (hlow : ((1 - ζ : ℝ) : ℂ) • S ≤ Y) (hup : Y ≤ ((1 + ζ : ℝ) : ℂ) • S) :
    ∃ F : Gate V q, F.supp = Z ∧ Y = F.op * S * F.opᴴ ∧ F.size ≤ 2 * ζ := by
  have h2 := restrict_mono Z hlow
  have h3 := restrict_mono Z hup
  rw [map_smul] at h2 h3
  obtain ⟨F, Fi, hF, hFi, hiF, hY, hF1, hF2⟩ :=
    exists_congruence (posDef_restrict hS hSZ) h0 h1 h2 h3
  obtain ⟨g, hg, hgF, hgs⟩ := exists_gate_embed Z hFi
  refine ⟨g, hg, ?_, by linarith⟩
  rw [hgF, ← embed_conjTranspose, hF, ← embed_restrict hSZ, ← embed_restrict hYZ, ← map_mul, ← map_mul,
    hY]

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- **Eqs. (237) and (238).** From the scalar law of Lemma 14 to matrices. Put
`Y j i = S i + (t j i / δ) (T i - S i)`. -/
theorem regroup_of_law [NeZero q] {n : ℕ} {w : Fin n → ℝ} {t : Fin n → I → ℝ} {δ : ℝ}
    (ht : ∀ j i, |t j i| ≤ 1) (hmom : ∀ A : Finset I, ∑ j, w j * ∏ i ∈ A, t j i = ∏ _i ∈ A, δ)
    (hδ : 0 ≤ δ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 2) {Z : I → Finset V} {S T : I → Op V q}
    (hS : ∀ i, (S i).PosDef) (hSZ : ∀ i, SupportedOn (Z i) (S i))
    (hTZ : ∀ i, SupportedOn (Z i) (T i)) (hlow : ∀ i, ((1 - δ : ℝ) : ℂ) • S i ≤ T i)
    (hup : ∀ i, T i ≤ ((1 + δ : ℝ) : ℂ) • S i) :
    ∃ Y : Fin n → I → Op V q, (∀ j i, (Y j i).PosSemidef ∧ SupportedOn (Z i) (Y j i)) ∧
      (∀ L : List I, L.Nodup → (L.map T).prod = ∑ j, (w j : ℂ) • (L.map (Y j)).prod) ∧
      ∀ j i, |t j i| ≤ ζ →
        ∃ F : Gate V q, F.supp = Z i ∧ Y j i = F.op * S i * F.opᴴ ∧ F.size ≤ 2 * ζ := by
  -- the normalized changes lie between `-S i` and `S i`
  let D : I → Op V q := fun i => ((δ⁻¹ : ℝ) : ℂ) • (T i - S i)
  have hTh : ∀ i, (T i).IsHermitian := fun i => by
    have := (Matrix.le_iff.mp (hlow i)).1.add (isHermitian_real_smul (hS i).1 (1 - δ))
    rwa [sub_add_cancel] at this
  have hquad : ∀ i v, -(δ * quad (S i) v) ≤ quad (T i - S i) v ∧
      quad (T i - S i) v ≤ δ * quad (S i) v := by
    intro i v
    have h2 := quad_mono (hlow i) v
    have h3 := quad_mono (hup i) v
    rw [quad_real_smul] at h2 h3
    rw [quad_sub]
    constructor <;> linarith
  have hT : ∀ i, S i + (δ : ℂ) • D i = T i := by
    intro i
    rcases hδ.eq_or_lt with h | h
    · -- for `δ = 0` the two matrices agree
      have h2 := hlow i
      have h3 := hup i
      rw [← h] at h2 h3
      simp only [sub_zero, add_zero, Complex.ofReal_one, one_smul] at h2 h3
      rw [← h, Complex.ofReal_zero, zero_smul, add_zero]
      exact le_antisymm h2 h3
    · simp only [D]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul,
        add_sub_cancel]
  have hDh : ∀ i, (D i).IsHermitian := fun i => isHermitian_real_smul ((hTh i).sub (hS i).1) _
  have hDq : ∀ i v, |quad (D i) v| ≤ quad (S i) v := by
    intro i v
    have h2 : 0 ≤ quad (S i) v := (hS i).posSemidef.re_dotProduct_nonneg v
    simp only [D]
    rw [quad_real_smul]
    rcases hδ.eq_or_lt with h | h
    · rw [← h, _root_.inv_zero, zero_mul, abs_zero]; exact h2
    · rw [abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
      exact abs_le.mpr (hquad i v)
  have hD1 : ∀ i, -S i ≤ D i := fun i => by
    rw [le_iff_quad (hS i).1.neg (hDh i)]
    intro v
    have h2 : quad (-S i) v = -quad (S i) v := by
      have := quad_real_smul (-1) (S i) v
      simpa using this
    rw [h2]
    exact (abs_le.mp (hDq i v)).1
  have hD2 : ∀ i, D i ≤ S i := fun i =>
    (le_iff_quad (hDh i) (hS i).1).mpr fun v => (abs_le.mp (hDq i v)).2
  have hYZ : ∀ j i, SupportedOn (Z i) (S i + (t j i : ℂ) • D i) := fun j i =>
    (hSZ i).add ((((hTZ i).sub (hSZ i)).smul _).smul _)
  refine ⟨fun j i => S i + (t j i : ℂ) • D i, fun j i => ⟨?_, hYZ j i⟩, fun L hL => ?_,
    fun j i hi => ?_⟩
  · have h2 := (band_le (hS i).posSemidef (hD1 i) (hD2 i) (ht j i)).1
    rw [sub_self, Complex.ofReal_zero, zero_smul, Matrix.le_iff, sub_zero] at h2
    exact h2
  · have h2 := prod_eq_sum (E := Op V q) hmom S D L hL ∅ fun _ _ => notMem_empty _
    simp only [prod_empty, mul_one, Complex.ofReal_one, one_smul] at h2
    rw [← h2]
    congr 1
    exact List.map_congr_left fun i _ => (hT i).symm
  · obtain ⟨h2, h3⟩ := band_le (hS i).posSemidef (hD1 i) (hD2 i) hi
    exact exists_gate_congruence (hS i) (hSZ i) (hYZ j i) h0 h1 h2 h3

end Spins

end Insertion

/-! ### Lemma 14 for matrices -/

section Regrouping
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
  {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {I : Type*} [Fintype I] [DecidableEq I]

/-- **Lemma 14 with Eqs. (237) and (238), for registers at the vertices of a mesh.** Let `S i` be
positive definite on the region `Z i`, and let `(1 - δ) S i ≤ T i ≤ (1 + δ) S i` with
`δ ≤ c / l²`. Then the ordered product of the `T i` is a finite positive combination of products of
positive operators `Y j i` on the same regions, such that

* a register `i` outside `exc j` has `Y j i = F S i F†` with `F` on `Z i` and
  `‖F - 1‖ + ‖F⁻¹ - 1‖ ≤ 2 ζ`,
* the registers in `exc j` form groups, named by `g`, of diameter at most `24 l (1 + log (1/ζ))` and
  at mutual distances larger than `4 l + 4`.

The list `L` is any enumeration of some of the registers. -/
theorem positive_regrouping {κ : ℕ} (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ) {l : ℕ} (hl : 2 ≤ l) {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (10 ^ 6 * (κ + 1)) / l ^ 2) {Z : I → Finset V} {S T : I → Op V q}
    (hS : ∀ i, (S i).PosDef) (hSZ : ∀ i, SupportedOn (Z i) (S i))
    (hTZ : ∀ i, SupportedOn (Z i) (T i)) (hlow : ∀ i, ((1 - δ : ℝ) : ℂ) • S i ≤ T i)
    (hup : ∀ i, T i ≤ ((1 + δ : ℝ) : ℂ) • S i) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (Y : Fin n → I → Op V q) (exc : Fin n → Finset I),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      (∀ j i, (Y j i).PosSemidef ∧ SupportedOn (Z i) (Y j i)) ∧
      (∀ L : List I, L.Nodup → (L.map T).prod = ∑ j, (w j : ℂ) • (L.map (Y j)).prod) ∧
      (∀ j, ∀ i ∉ exc j, ∃ F : Gate V q,
        F.supp = Z i ∧ Y j i = F.op * S i * F.opᴴ ∧ F.size ≤ 2 * ζ) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i ∈ exc j, ∀ i' ∈ exc j,
        (g i = g i' → (supDist (pos i) (pos i') : ℝ) ≤ 24 * l * (1 + Real.log (1 / ζ))) ∧
        (g i ≠ g i' → 4 * l + 4 < supDist (pos i) (pos i')) := by
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ :=
    separated_signs_explicit pos hκ hl hζ0 hζ1 (ε := fun _ => δ) fun _ => ⟨hδ0, hδ⟩
  obtain ⟨Y, hY, hprod, hgood⟩ :=
    Insertion.regroup_of_law ht hmom hδ0 hζ0.le hζ1.le hS hSZ hTZ hlow hup
  refine ⟨n, w, Y, fun j => univ.filter fun i => ζ < |t j i|, hw, by simpa using hmom ∅, hY, hprod,
    fun j i hi => hgood j i (by simpa using hi), fun j => ?_⟩
  obtain ⟨g, hg⟩ := hg j
  exact ⟨g, fun i hi i' hi' => hg i i' (mem_filter.mp hi).2 (mem_filter.mp hi').2⟩

/-- **Lemma 14 with Eqs. (237) and (238), for registers on the edges of a mesh.** The register `i`
occupies the positions `ends i`, all within distance one of `pos i`. The diameters and distances of
the exceptional groups are those of the sets `ends i`. -/
theorem positive_regrouping_edges {κ : ℕ} (pos : I → ZMod N₁ × ZMod N₂)
    (hκ : ∀ p, (univ.filter fun i => pos i = p).card ≤ κ)
    (ends : I → Finset (ZMod N₁ × ZMod N₂)) (hends : ∀ i, ∀ p ∈ ends i, supDist (pos i) p ≤ 1)
    {l : ℕ} (hl : 2 ≤ l) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (10 ^ 6 * (κ + 1)) / l ^ 2) {Z : I → Finset V} {S T : I → Op V q}
    (hS : ∀ i, (S i).PosDef) (hSZ : ∀ i, SupportedOn (Z i) (S i))
    (hTZ : ∀ i, SupportedOn (Z i) (T i)) (hlow : ∀ i, ((1 - δ : ℝ) : ℂ) • S i ≤ T i)
    (hup : ∀ i, T i ≤ ((1 + δ : ℝ) : ℂ) • S i) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (Y : Fin n → I → Op V q) (exc : Fin n → Finset I),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      (∀ j i, (Y j i).PosSemidef ∧ SupportedOn (Z i) (Y j i)) ∧
      (∀ L : List I, L.Nodup → (L.map T).prod = ∑ j, (w j : ℂ) • (L.map (Y j)).prod) ∧
      (∀ j, ∀ i ∉ exc j, ∃ F : Gate V q,
        F.supp = Z i ∧ Y j i = F.op * S i * F.opᴴ ∧ F.size ≤ 2 * ζ) ∧
      ∀ j, ∃ g : I → ℕ, ∀ i ∈ exc j, ∀ i' ∈ exc j, ∀ p ∈ ends i, ∀ p' ∈ ends i',
        (g i = g i' → (supDist p p' : ℝ) ≤ 28 * l * (1 + Real.log (1 / ζ))) ∧
        (g i ≠ g i' → 4 * l + 4 < supDist p p') := by
  obtain ⟨n, w, t, hw, ht, hmom, hg⟩ :=
    separated_signs_edges pos hκ ends hends hl hζ0 hζ1 (ε := fun _ => δ) fun _ => ⟨hδ0, hδ⟩
  obtain ⟨Y, hY, hprod, hgood⟩ :=
    Insertion.regroup_of_law ht hmom hδ0 hζ0.le hζ1.le hS hSZ hTZ hlow hup
  refine ⟨n, w, Y, fun j => univ.filter fun i => ζ < |t j i|, hw, by simpa using hmom ∅, hY, hprod,
    fun j i hi => hgood j i (by simpa using hi), fun j => ?_⟩
  obtain ⟨g, hg⟩ := hg j
  exact ⟨g, fun i hi i' hi' => hg i i' (mem_filter.mp hi).2 (mem_filter.mp hi').2⟩

end Regrouping

/-! ### Changes of the good registers, and Eq. (235) -/

section Changes
open Insertion

/-- **Eq. (237), change of the reference.** If the matrix `T` is within the relative error `η` of the
weight `Q`, Eq. (236), and the reference `S` is within the relative error `δ` of `Q`, Eq. (222), then `T`
is within the relative error `2 (η + δ)` of `S`. -/
theorem change_reference {n : Type*} [Fintype n] [DecidableEq n] {Q S T : Matrix n n ℂ}
    (hQ : Q.PosSemidef) {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hηδ : η + δ ≤ 1 / 2)
    (hT₁ : ((1 - η : ℝ) : ℂ) • Q ≤ T) (hT₂ : T ≤ ((1 + η : ℝ) : ℂ) • Q)
    (hS₁ : ((1 - δ : ℝ) : ℂ) • Q ≤ S) (hS₂ : S ≤ ((1 + δ : ℝ) : ℂ) • Q) :
    ((1 - 2 * (η + δ) : ℝ) : ℂ) • S ≤ T ∧ T ≤ ((1 + 2 * (η + δ) : ℝ) : ℂ) • S := by
  have hherm : ∀ {A : Matrix n n ℂ} {c : ℝ}, (c : ℂ) • Q ≤ A → A.IsHermitian := fun {A c} h => by
    have := (Matrix.le_iff.mp h).1.add (isHermitian_real_smul hQ.1 c)
    rwa [sub_add_cancel] at this
  have hSh := hherm hS₁
  have hTh := hherm hT₁
  rw [le_iff_quad (isHermitian_real_smul hSh _) hTh, le_iff_quad hTh (isHermitian_real_smul hSh _),
    ← forall_and]
  intro v
  have h0 : 0 ≤ quad Q v := hQ.re_dotProduct_nonneg v
  have h1 := quad_mono hT₁ v
  have h2 := quad_mono hT₂ v
  have h3 := quad_mono hS₁ v
  have h4 := quad_mono hS₂ v
  rw [quad_real_smul] at h1 h2 h3 h4 ⊢
  rw [quad_real_smul]
  have h5 : 0 ≤ quad S v := by nlinarith
  constructor
  · have h6 : (1 - 2 * (η + δ)) * quad S v ≤ (1 - 2 * (η + δ)) * ((1 + δ) * quad Q v) :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have h7 : (1 - 2 * (η + δ)) * (1 + δ) ≤ 1 - η := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 h0
    nlinarith
  · have h6 : (1 + 2 * (η + δ)) * ((1 - δ) * quad Q v) ≤ (1 + 2 * (η + δ)) * quad S v :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h7 : 1 + η ≤ (1 + 2 * (η + δ)) * (1 - δ) := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 h0
    nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The product of conjugates on disjoint supports is the conjugate of the product. -/
theorem Insertion.prod_conj {I : Type*} (F : I → Gate V q) (S : I → Op V q) (L : List I)
    (hS : ∀ i ∈ L, SupportedOn (F i).supp (S i))
    (hL : L.Pairwise fun i j => Disjoint (F i).supp (F j).supp) :
    (L.map fun i => (F i).op * S i * (F i).opᴴ).prod =
      gprod (L.map F) * (L.map S).prod * (gprod (L.map F))ᴴ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.pairwise_cons.mp hL
    have h1 := ih (fun k hk => hS k (List.mem_cons_of_mem _ hk)) hL
    simp only [List.map_cons, List.prod_cons, gprod_cons]
    rw [h1, conjTranspose_mul]
    have hG : SupportedOn (suppUnion (fun k => (F k).supp) L) (gprod (L.map F)) :=
      supportedOn_gprod fun g hg => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
        exact subset_suppUnion (S := fun k => (F k).supp) hk
    have hd : Disjoint (F i).supp (suppUnion (fun k => (F k).supp) L) :=
      disjoint_suppUnion_right.mpr fun k hk => hi k hk
    have hSi := hS i (List.mem_cons_self ..)
    have hP : SupportedOn (suppUnion (fun k => (F k).supp) L) (L.map S).prod :=
      SupportedOn.list_prod fun A hA => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hA
        exact (hS k (List.mem_cons_of_mem _ hk)).mono (subset_suppUnion (S := fun k => (F k).supp) hk)
    have c1 := (F i).supp_op.conjTranspose.mul_comm hG hd
    have c2 := hSi.mul_comm hG hd
    have c3 := (F i).supp_op.conjTranspose.mul_comm hP hd
    have c4 := (F i).supp_op.conjTranspose.mul_comm hG.conjTranspose hd
    generalize gprod (L.map F) = G at *
    generalize (L.map S).prod = R at *
    calc (F i).op * S i * (F i).opᴴ * (G * R * Gᴴ)
        = (F i).op * S i * ((F i).opᴴ * G) * R * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = (F i).op * (S i * G) * ((F i).opᴴ * R) * Gᴴ := by rw [c1]; simp only [Matrix.mul_assoc]
      _ = (F i).op * G * S i * R * ((F i).opᴴ * Gᴴ) := by rw [c2, c3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [c4]; simp only [Matrix.mul_assoc]

/-- **The changes of the good registers as one layer.** For one term of `positive_regrouping` on disjoint
registers, the changes `F` of Eq. (238) come out of the product as one layer of weak gates on the two
sides. In between the good registers carry `S i` and the exceptional ones `Y i`. -/
theorem pull_out_congruences {I : Type*} [DecidableEq I] {Z : I → Finset V} {S Y : I → Op V q}
    {exc : Finset I} {ζ : ℝ} (hζ : 0 ≤ ζ) (hS : ∀ i, SupportedOn (Z i) (S i))
    (hY : ∀ i, SupportedOn (Z i) (Y i)) (h : ∀ i ∉ exc, ∃ F : Gate V q,
      F.supp = Z i ∧ Y i = F.op * S i * F.opᴴ ∧ F.size ≤ 2 * ζ) :
    ∃ F : I → Gate V q, (∀ i, (F i).supp = Z i ∧ (F i).size ≤ 2 * ζ) ∧
      ∀ L : List I, L.Pairwise (fun i j => Disjoint (Z i) (Z j)) → DisjointLayer (L.map F) ∧
        (L.map Y).prod = gprod (L.map F) * (L.map fun i => if i ∈ exc then Y i else S i).prod *
          (gprod (L.map F))ᴴ := by
  have h1 : ∀ i, ∃ F : Gate V q, (F.supp = Z i ∧ F.size ≤ 2 * ζ) ∧
      Y i = F.op * (if i ∈ exc then Y i else S i) * F.opᴴ := by
    intro i
    by_cases hi : i ∈ exc
    · refine ⟨Gate.idle (Z i), ⟨rfl, ?_⟩, ?_⟩
      · change ‖(1 : Op V q) - 1‖ + ‖(1 : Op V q) - 1‖ ≤ 2 * ζ
        rw [sub_self, norm_zero, add_zero]; linarith
      · change Y i = 1 * _ * (1 : Op V q)ᴴ
        rw [if_pos hi, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · obtain ⟨F, hF, hFY, hFs⟩ := h i hi
      exact ⟨F, ⟨hF, hFs⟩, by rw [if_neg hi]; exact hFY⟩
  choose F hF hFY using h1
  refine ⟨F, hF, fun L hL => ?_⟩
  have hL' : L.Pairwise fun i j => Disjoint (F i).supp (F j).supp :=
    hL.imp fun {i j} h => by rwa [(hF i).1, (hF j).1]
  refine ⟨disjointLayer_map_iff.mpr hL', ?_⟩
  rw [← prod_conj F _ L (fun i _ => ?_) hL']
  · exact congrArg List.prod (List.map_congr_left fun i _ => hFY i)
  · rw [(hF i).1]
    split_ifs
    exacts [hY i, hS i]

/-- **Eq. (235) for simultaneous cuts.** Every cut `i` has its own operation `T i`, ratio `G i` and
multiplier `K i = √Q_i D_i⁻¹`, with `T i R K i = R G i`. The copy matrices `G i` and `K i` act on
disjoint registers `Z i`. Then one replacement at a time gives the product formula. -/
theorem exact_replacement_list {I : Type*} {Z : I → Finset V} {T K G : I → Op V q} {R : Op V q}
    (L : List I) (hd : L.Pairwise fun i j => Disjoint (Z i) (Z j))
    (hK : ∀ i ∈ L, SupportedOn (Z i) (K i)) (hG : ∀ i ∈ L, SupportedOn (Z i) (G i))
    (h : ∀ i ∈ L, T i * R * K i = R * G i) :
    (L.map T).prod * R * (L.map fun i => K i * (K i)ᴴ).prod * ((L.map T).prod * R)ᴴ =
      R * (L.map G).prod * (R * (L.map G).prod)ᴴ := by
  -- the product of the multipliers
  have h1 : (L.map T).prod * R * (L.map K).prod = R * (L.map G).prod ∧
      (L.map fun i => K i * (K i)ᴴ).prod = (L.map K).prod * ((L.map K).prod)ᴴ := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
      have hi0 : i ∈ i :: L := List.mem_cons_self ..
      have hmem : ∀ {k}, k ∈ L → k ∈ i :: L := fun hk => List.mem_cons_of_mem _ hk
      obtain ⟨h2, h3⟩ := ih hd2 (fun k hk => hK k (hmem hk)) (fun k hk => hG k (hmem hk))
        fun k hk => h k (hmem hk)
      have hdis : Disjoint (Z i) (suppUnion Z L) := disjoint_suppUnion_right.mpr fun k hk => hd1 k hk
      have hprod : ∀ {F : I → Op V q}, (∀ k ∈ L, SupportedOn (Z k) (F k)) →
          SupportedOn (suppUnion Z L) (L.map F).prod := fun {F} hF =>
        SupportedOn.list_prod fun B hB => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
          exact (hF k hk).mono (subset_suppUnion hk)
      have c1 := (hK i hi0).mul_comm (hprod fun k hk => hK k (hmem hk)) hdis
      have c2 := (hK i hi0).mul_comm (hprod fun k hk => hG k (hmem hk)) hdis
      have c3 := (hK i hi0).conjTranspose.mul_comm (hprod fun k hk => hK k (hmem hk)) hdis
      simp only [List.map_cons, List.prod_cons]
      constructor
      · calc T i * (L.map T).prod * R * (K i * (L.map K).prod)
            = T i * ((L.map T).prod * R * (L.map K).prod) * K i := by
              rw [c1]; simp only [Matrix.mul_assoc]
          _ = (T i * R * K i) * (L.map G).prod := by
              rw [h2, Matrix.mul_assoc _ _ (K i), Matrix.mul_assoc R, ← c2]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [h i hi0, Matrix.mul_assoc]
      · rw [h3, conjTranspose_mul, c1, ← Matrix.mul_assoc, Matrix.mul_assoc (K i), c3]
        have c4 := (hK i hi0).mul_comm (hprod fun k hk => hK k (hmem hk)) hdis
        have c5 := congrArg conjTranspose c4
        rw [conjTranspose_mul, conjTranspose_mul] at c5
        calc K i * ((L.map K).prod * (K i)ᴴ) * ((L.map K).prod)ᴴ
            = (K i * (L.map K).prod) * ((K i)ᴴ * ((L.map K).prod)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [c4, c5]
  rw [h1.2, ← h1.1]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end Changes

namespace Insertion

/-! ### Kronecker products with an identity -/

section Kron
variable {o ι κ g : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype g] [DecidableEq g]

theorem norm_le_of_vnorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {X : Matrix m n ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, vnorm (X *ᵥ v) ≤ c * vnorm v) : ‖X‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun v => h v.ofLp

omit [DecidableEq ι] in
/-- `‖X ⊗ 1‖ ≤ ‖X‖`, for rectangular `X`. -/
theorem norm_kronecker_one_le (X : Matrix ι κ ℂ) : ‖X ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖X‖ := by
  refine norm_le_of_vnorm_le (norm_nonneg _) fun v => ?_
  have h1 : ∀ y : o, vnorm (X *ᵥ fun k => v (k, y)) ^ 2 ≤ ‖X‖ ^ 2 * vnorm (fun k => v (k, y)) ^ 2 :=
    fun y => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_le _ _) 2
  have h2 : ∀ p : ι × o, ((X ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ v) p = (X *ᵥ fun k => v (k, p.2)) p.1 := by
    rintro ⟨i, y⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have h3 : vnorm ((X ⊗ₖ (1 : Matrix o o ℂ)) *ᵥ v) ^ 2 ≤ (‖X‖ * vnorm v) ^ 2 := by
    rw [vnorm_sq, mul_pow, vnorm_sq v, Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type,
      sum_comm (f := fun k y => ‖v (k, y)‖ ^ 2), mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := h1 y
    rw [vnorm_sq, vnorm_sq] at this
    simpa only [h2] using this
  exact le_of_sq_le_sq h3 (mul_nonneg (norm_nonneg _) (vnorm_nonneg _))

omit [DecidableEq o] in
/-- The matrix with the entries of a vector has norm at most the norm of the vector. -/
theorem norm_of_le_vnorm (v : o × g → ℂ) : ‖(of fun x u => v (x, u) : Matrix o g ℂ)‖ ≤ vnorm v := by
  refine norm_le_of_vnorm_le (vnorm_nonneg _) fun z => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))
  rw [vnorm_sq, mul_pow, vnorm_sq v, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun x _ => ?_
  have h := abs_inner_le (star fun u => v (x, u)) z
  rw [star_star] at h
  have h1 : vnorm (star fun u => v (x, u)) ^ 2 = ∑ u, ‖v (x, u)‖ ^ 2 := by simp [vnorm_sq]
  rw [← h1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Kron

/-! ### Spectators -/

section Spectators
variable {n n' κ : Type*} [Fintype n] [Fintype n'] [Fintype κ]

/-- The map `id ⊗ Φ` on matrices on `R × n`: apply `Φ` to every block. -/
def onBlocks (R : Type*) (Φ : Matrix n n ℂ → Matrix n' n' ℂ) (X : Matrix (R × n) (R × n) ℂ) :
    Matrix (R × n') (R × n') ℂ :=
  of fun x y => Φ (X.submatrix (Prod.mk x.1) (Prod.mk y.1)) x.2 y.2

omit [Fintype n] [Fintype n'] in
/-- An identity between maps of the form `X ↦ ∑ p_e W_e Ψ(X) W_e†` also holds with spectators. -/
theorem sum_conj_onBlocks {N : ℕ} {p : Fin N → ℝ} {W : Fin N → Matrix n' κ ℂ}
    {Ψ : Matrix n n ℂ → Matrix κ κ ℂ} {Φ : Matrix n n ℂ → Matrix n' n' ℂ}
    (h : ∀ X, ∑ e, (p e : ℂ) • (W e * Ψ X * (W e)ᴴ) = Φ X) (R : Type*) [Fintype R] [DecidableEq R]
    (X : Matrix (R × n) (R × n) ℂ) :
    ∑ e, (p e : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ W e) * onBlocks R Ψ X * ((1 : Matrix R R ℂ) ⊗ₖ W e)ᴴ) =
      onBlocks R Φ X := by
  ext ⟨r, i⟩ ⟨r', j⟩
  have h1 := congrFun (congrFun (h (X.submatrix (Prod.mk r) (Prod.mk r'))) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, one_kronecker_conj_apply] at h1 ⊢
  exact h1

end Spectators

/-! ### A fresh inside -/

section Fresh
variable {A B g o : Type*} [Fintype A] [Fintype B] [Fintype g] [Fintype o] [DecidableEq A]
  [DecidableEq B] [DecidableEq g] [DecidableEq o]

/-- The purity of the marginal on `B` is at most `|A| ‖m‖`, Eq. (240). -/
theorem purity_le {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef) (htr : m.trace = 1) :
    (trace (matPtrace1 m * matPtrace1 m)).re ≤ Fintype.card A * ‖m‖ := by
  have h1 : matPtrace1 m = ∑ a : A, m.submatrix (Prod.mk a) (Prod.mk a) := by
    ext i j; simp [matPtrace1, Matrix.sum_apply]
  have h2 : ‖matPtrace1 m‖ ≤ Fintype.card A * ‖m‖ := by
    rw [h1]
    refine (norm_sum_le_of_le _ fun a _ =>
      norm_submatrix_le m (Prod.mk_right_injective a) (Prod.mk_right_injective a)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h3 : trNorm (matPtrace1 m) = 1 := by
    rw [trNorm_of_posSemidef (posSemidef_matPtrace1 hm), trace_matPtrace1, htr, Complex.one_re]
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
  rw [h3, mul_one]
  exact h2

/-- The marginal on `g × A` of the vector with matrix `w`, minus that of `1 ⊗ m`. -/
def bandError (m : Matrix (A × B) (A × B) ℂ) (w : Matrix (A × B) g ℂ) : Matrix (g × A) (g × A) ℂ :=
  of fun x y => ∑ b, w (x.2, b) x.1 * star (w (y.2, b) y.1) -
    if x.1 = y.1 then matPtrace2 m x.2 y.2 else 0

/-- The ensemble lemma for the channel `X ↦ Tr (X) m` with reference. The first identity is the exact
average. The second one keeps the marginals on the reference and the band `A`. -/
theorem exists_columns [Nonempty g] {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) : ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Matrix (A × B) g ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ i j u u', ∑ e, (p e : ℂ) * (w e i u * star (w e j u')) = if u = u' then m i j else 0) ∧
      (∀ e, ∑ i, ∑ u, ‖w e i u‖ ^ 2 = Fintype.card g) ∧
      ∀ e, trNorm (bandError m (w e)) ≤
        32 * ((Fintype.card g : ℝ) ^ (3 / 2 : ℝ) * (Fintype.card A * √‖m‖)) := by
  set N : ℝ := (Fintype.card g : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  -- the normalized Choi state
  let σ : Matrix ((g × A) × B) ((g × A) × B) ℂ := (N : ℂ)⁻¹ •
    ((1 : Matrix g g ℂ) ⊗ₖ m).submatrix (Equiv.prodAssoc g A B) (Equiv.prodAssoc g A B)
  have he : ∀ u u' a a' b b', σ ((u, a), b) ((u', a'), b') =
      (N : ℂ)⁻¹ * if u = u' then m (a, b) (a', b') else 0 := by
    intro u u' a a' b b'
    simp [σ, one_apply]
  have hσ : σ.PosSemidef := by
    have h1 : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
    exact ((PosSemidef.one.kronecker hm).submatrix _).smul h1
  have hσtr : σ.trace = 1 := by
    have h1 : ((1 : Matrix g g ℂ) ⊗ₖ m).trace = N := by
      rw [trace_kronecker, htr, trace_one, mul_one, hN]; simp
    simp only [σ]
    have h2 : (((1 : Matrix g g ℂ) ⊗ₖ m).submatrix (Equiv.prodAssoc g A B)
        (Equiv.prodAssoc g A B)).trace = N := by
      rw [← h1]
      exact (Equiv.prodAssoc g A B).sum_comp fun i => ((1 : Matrix g g ℂ) ⊗ₖ m) i i
    rw [trace_smul, h2, smul_eq_mul, inv_mul_cancel₀ hNc]
  have hσA : ∀ x y : g × A, matPtrace2 σ x y =
      (N : ℂ)⁻¹ * if x.1 = y.1 then matPtrace2 m x.2 y.2 else 0 := by
    intro x y
    simp only [matPtrace2, he, ← mul_sum]
    split_ifs <;> simp
  have hσB : matPtrace1 σ = matPtrace1 m := by
    ext b b'
    simp only [matPtrace1, he, if_true, Fintype.sum_prod_type, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, show ((Fintype.card g : ℕ) : ℂ) = (N : ℂ) by rw [hN]; simp,
      inv_mul_cancel₀ hNc, one_mul]
  obtain ⟨n, p, v, hp0, hp1, hv1, hv, hb⟩ := exists_pure_ensemble hσ hσtr
  have hs : star (√N : ℂ) = (√N : ℂ) := Complex.conj_ofReal _
  have hss : (√N : ℂ) * (√N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN0.le]
  let w : Fin n → Matrix (A × B) g ℂ := fun e i u => (√N : ℂ) * v e ((u, i.1), i.2)
  refine ⟨n, p, w, hp0, hp1, fun i j u u' => ?_, fun e => ?_, fun e => ?_⟩
  · have h2 : ∑ e, (p e : ℂ) * (v e ((u, i.1), i.2) * star (v e ((u', j.1), j.2))) =
        σ ((u, i.1), i.2) ((u', j.1), j.2) := by
      conv_rhs => rw [hv]
      simp only [Matrix.sum_apply, Matrix.smul_apply, ket, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul]
    calc ∑ e, (p e : ℂ) * (w e i u * star (w e j u'))
        = (N : ℂ) * ∑ e, (p e : ℂ) * (v e ((u, i.1), i.2) * star (v e ((u', j.1), j.2))) := by
          rw [mul_sum]
          refine sum_congr rfl fun e _ => ?_
          simp only [w]
          rw [star_mul', hs, ← hss]; ring
      _ = _ := by rw [h2, he, mul_inv_cancel_left₀ hNc]
  · have h2 : ∑ u, ∑ a, ∑ b, ‖v e ((u, a), b)‖ ^ 2 = 1 := by
      have h3 := vnorm_sq (v e)
      rw [hv1, one_pow, Fintype.sum_prod_type, Fintype.sum_prod_type] at h3
      exact h3.symm
    have h3 : ∀ i u, ‖w e i u‖ ^ 2 = N * ‖v e ((u, i.1), i.2)‖ ^ 2 := fun i u => by
      simp only [w]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hN0.le]
    rw [sum_comm]
    simp only [h3, Fintype.sum_prod_type, ← mul_sum, h2, mul_one]
  · have h1 : bandError m (w e) = (N : ℂ) • (matPtrace2 (ket (v e)) - matPtrace2 σ) := by
      ext x y
      simp only [bandError, of_apply, Matrix.smul_apply, Matrix.sub_apply, hσA, smul_eq_mul,
        mul_sub, mul_inv_cancel_left₀ hNc]
      congr 1
      simp only [matPtrace2, ket, vecMulVec_apply, Pi.star_apply, mul_sum, w]
      refine sum_congr rfl fun b _ => ?_
      rw [star_mul', hs, ← hss]; ring
    rw [h1, trNorm_smul, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    refine (mul_le_mul_of_nonneg_left (hb e) hN0.le).trans ?_
    rw [hσB, Fintype.card_prod]
    have h2 : √(((Fintype.card g * Fintype.card A : ℕ) : ℝ) *
        (trace (matPtrace1 m * matPtrace1 m)).re) ≤ √N * (Fintype.card A * √‖m‖) := by
      have h3 : √N * (Fintype.card A * √‖m‖) = √(N * (Fintype.card A ^ 2 * ‖m‖)) := by
        rw [Real.sqrt_mul hN0.le, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [h3]
      apply Real.sqrt_le_sqrt
      push_cast
      have h4 := mul_le_mul_of_nonneg_left (purity_le hm htr)
        (by positivity : 0 ≤ N * Fintype.card A)
      rw [← hN]
      nlinarith
    have h5 : N ^ (3 / 2 : ℝ) = N * √N := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0,
        Real.rpow_one]
    rw [h5]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ N * 32)
    calc N * (32 * √(((Fintype.card g * Fintype.card A : ℕ) : ℝ) *
          (trace (matPtrace1 m * matPtrace1 m)).re))
        = N * 32 * √(((Fintype.card g * Fintype.card A : ℕ) : ℝ) *
          (trace (matPtrace1 m * matPtrace1 m)).re) := by ring
      _ ≤ N * 32 * (√N * (Fintype.card A * √‖m‖)) := this
      _ = _ := by ring

variable (B) in
/-- The matrix `T ⊗ 1` on `o × (A × B)` that acts on `o × A` only. -/
def onBand (T : Matrix (o × A) (o × A) ℂ) : Matrix (o × (A × B)) (o × (A × B)) ℂ :=
  reindex (Equiv.prodAssoc o A B) (Equiv.prodAssoc o A B) (T ⊗ₖ (1 : Matrix B B ℂ))

omit [Fintype A] [Fintype B] [Fintype o] [DecidableEq A] [DecidableEq o] in
theorem onBand_apply (T : Matrix (o × A) (o × A) ℂ) (x y : o) (a a' : A) (b b' : B) :
    onBand B T (x, (a, b)) (y, (a', b')) = if b = b' then T (x, a) (y, a') else 0 := by
  simp [onBand, one_apply]

omit [DecidableEq A] [DecidableEq o] in
theorem onBand_gram (T : Matrix (o × A) (o × A) ℂ) : (onBand B T)ᴴ * onBand B T = onBand B (Tᴴ * T) := by
  rw [onBand, onBand, reindex_apply, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

theorem norm_onBand_le (T : Matrix (o × A) (o × A) ℂ) : ‖onBand B T‖ ≤ ‖T‖ := by
  rw [onBand, reindex_apply]
  exact (norm_submatrix_le _ (Equiv.injective _) (Equiv.injective _)).trans (norm_kronecker_one_le _)

/-- The norm is the same if `B` is not empty. -/
theorem norm_onBand [Nonempty B] (T : Matrix (o × A) (o × A) ℂ) : ‖onBand B T‖ = ‖T‖ := by
  refine (norm_onBand_le T).antisymm ?_
  obtain ⟨b⟩ := ‹Nonempty B›
  have h : T = (onBand B T).submatrix (fun x : o × A => (x.1, (x.2, b)))
      fun x : o × A => (x.1, (x.2, b)) := by
    ext ⟨x, a⟩ ⟨y, a'⟩
    rw [submatrix_apply, onBand_apply, if_pos rfl]
  have hinj : Function.Injective fun x : o × A => (x.1, (x.2, b)) := by
    rintro ⟨x, a⟩ ⟨y, a'⟩ h
    simpa using h
  conv_lhs => rw [h]
  exact norm_submatrix_le _ hinj hinj

theorem sum_rotate {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K] (F : X → Y → K → ℂ) :
    ∑ x, ∑ y, ∑ k, F x y k = ∑ k, ∑ x, ∑ y, F x y k := by
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]

omit [Fintype g] [DecidableEq A] [DecidableEq g] in
/-- The Gram matrix of `(1 ⊗ w)`, with a matrix `N ⊗ 1` in between, in terms of the band marginal. -/
theorem gram_apply (w : Matrix (A × B) g ℂ) (N : Matrix (o × A) (o × A) ℂ) (x y : o) (u u' : g) :
    (((1 : Matrix o o ℂ) ⊗ₖ w)ᴴ * onBand B N * ((1 : Matrix o o ℂ) ⊗ₖ w)) (x, u) (y, u') =
      ∑ a, ∑ a', N (x, a) (y, a') * ∑ b, w (a', b) u' * star (w (a, b) u) := by
  have e1 : ((1 : Matrix o o ℂ) ⊗ₖ w)ᴴ = (1 : Matrix o o ℂ) ⊗ₖ wᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have e2 : (1 : Matrix o o ℂ) ⊗ₖ w = ((1 : Matrix o o ℂ) ⊗ₖ wᴴ)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
  rw [e1]
  conv_lhs => rw [e2]
  rw [one_kronecker_conj_apply, mul_mul_conjTranspose_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun b _ => Fintype.sum_prod_type _, sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single b]
  · rw [submatrix_apply, onBand_apply, if_pos rfl, conjTranspose_apply, conjTranspose_apply, star_star,
      mul_comm (star _)]
  · intro b' _ hb
    rw [submatrix_apply, onBand_apply, if_neg hb.symm, zero_mul]
  · intro h; exact absurd (mem_univ b) h

omit [DecidableEq A] in
/-- The Gram matrix with the density `m` in place of the vector. -/
theorem matPtrace2_onBand (m : Matrix (A × B) (A × B) ℂ) (N : Matrix (o × A) (o × A) ℂ) (x y : o) :
    matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * onBand B N) x y =
      ∑ a, ∑ a', N (x, a) (y, a') * matPtrace2 m a' a := by
  have h1 : ∀ i : A × B, (((1 : Matrix o o ℂ) ⊗ₖ m) * onBand B N) (x, i) (y, i) =
      ∑ a, m i (a, i.2) * N (x, a) (y, i.1) := by
    rintro ⟨a', b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single b]
      · rw [kroneckerMap_apply, one_apply_eq, one_mul, onBand_apply, if_pos rfl]
      · intro b' _ hb; rw [onBand_apply, if_neg hb, mul_zero]
      · intro h; exact absurd (mem_univ b) h
    · intro z _ hz
      exact sum_eq_zero fun i _ => by rw [kroneckerMap_apply, one_apply_ne hz.symm, zero_mul, zero_mul]
    · intro h; exact absurd (mem_univ x) h
  rw [matPtrace2, sum_congr rfl fun i _ => h1 i, Fintype.sum_prod_type]
  simp only []
  rw [sum_congr rfl fun a' _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [matPtrace2, mul_sum]
  exact sum_congr rfl fun b _ => mul_comm _ _

/-- **Eq. (241).** The Gram matrix of `T (1 ⊗ w)` differs from that of the density `m` by at most
`‖T‖²` times the trace norm of the error of the marginal on the reference and the band. -/
theorem norm_gram_sub_le (m : Matrix (A × B) (A × B) ℂ) (w : Matrix (A × B) g ℂ)
    (T : Matrix (o × A) (o × A) ℂ) :
    ‖(onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w))ᴴ * (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w)) -
      matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * ((onBand B T)ᴴ * onBand B T)) ⊗ₖ (1 : Matrix g g ℂ)‖ ≤
      ‖T‖ ^ 2 * trNorm (bandError m w) := by
  set N := Tᴴ * T with hN
  have hNn : ‖N‖ = ‖T‖ ^ 2 := by rw [hN, l2_opNorm_conjTranspose_mul_self, sq]
  set E := (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w))ᴴ * (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w)) -
    matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * ((onBand B T)ᴴ * onBand B T)) ⊗ₖ (1 : Matrix g g ℂ) with hE
  have hEe : ∀ x u y u', E (x, u) (y, u') =
      ∑ a, ∑ a', N (x, a) (y, a') * bandError m w (u', a') (u, a) := by
    intro x u y u'
    have e1 : (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w))ᴴ * (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w)) =
        ((1 : Matrix o o ℂ) ⊗ₖ w)ᴴ * onBand B N * ((1 : Matrix o o ℂ) ⊗ₖ w) := by
      rw [conjTranspose_mul, hN, ← onBand_gram]; simp only [Matrix.mul_assoc]
    rw [hE, e1, onBand_gram, ← hN, Matrix.sub_apply, gram_apply, kroneckerMap_apply, matPtrace2_onBand,
      sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun a' _ => ?_
    rw [bandError, of_apply, mul_sub]
    congr 1
    rw [one_apply, mul_ite, mul_one, mul_zero, mul_ite, mul_zero]
    simp only [eq_comm]
  -- the sesquilinear form is a trace against the error of the marginal
  have hform : ∀ s v : o × g → ℂ, ‖star s ⬝ᵥ (E *ᵥ v)‖ ≤
      ‖N‖ * trNorm (bandError m w) * (vnorm s * vnorm v) := by
    intro s v
    let U : (o × g → ℂ) → Matrix (o × A) (g × A) ℂ := fun z =>
      (of fun x u => z (x, u) : Matrix o g ℂ) ⊗ₖ (1 : Matrix A A ℂ)
    have hU : ∀ z, ‖U z‖ ≤ vnorm z := fun z => (norm_kronecker_one_le _).trans (norm_of_le_vnorm z)
    have hUe : ∀ z x a u a', U z (x, a) (u, a') = if a = a' then z (x, u) else 0 := by
      intro z x a u a'
      simp only [U, kroneckerMap_apply, of_apply, one_apply, mul_ite, mul_one, mul_zero]
    have hUN : ∀ u a u' a', ((U s)ᴴ * N * U v) (u, a) (u', a') =
        ∑ x, ∑ y, star (s (x, u)) * N (x, a) (y, a') * v (y, u') := by
      intro u a u' a'
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, hUe, apply_ite star,
        star_zero, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]
      exact sum_comm
    have h1 : star s ⬝ᵥ (E *ᵥ v) = trace (((U s)ᴴ * N * U v) * bandError m w) := by
      generalize (U s)ᴴ * N * U v = X at hUN ⊢
      simp only [trace, diag_apply, Matrix.mul_apply, dotProduct, mulVec, Fintype.sum_prod_type,
        Pi.star_apply, hEe, hUN, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_rotate, sum_comm (s := (univ : Finset A))]
      refine sum_congr rfl fun u' _ => ?_
      rw [sum_rotate]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_rotate]
      exact sum_congr rfl fun a' _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [h1]
    refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
    have h2 : opNorm ((U s)ᴴ * N * U v) ≤ vnorm s * ‖N‖ * vnorm v := by
      change ‖(U s)ᴴ * N * U v‖ ≤ _
      refine (l2_opNorm_mul _ _).trans ?_
      refine mul_le_mul ((l2_opNorm_mul _ _).trans ?_) (hU v) (norm_nonneg _)
        (mul_nonneg (vnorm_nonneg _) (norm_nonneg _))
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right (hU s) (norm_nonneg _)
    calc opNorm ((U s)ᴴ * N * U v) * trNorm (bandError m w)
        ≤ (vnorm s * ‖N‖ * vnorm v) * trNorm (bandError m w) :=
          mul_le_mul_of_nonneg_right h2 (trNorm_nonneg _)
      _ = _ := by ring
  rw [← hNn]
  refine norm_le_of_vnorm_le (mul_nonneg (norm_nonneg _) (trNorm_nonneg _)) fun v => ?_
  have h1 := hform (E *ᵥ v) v
  rw [star_dotProduct_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  by_contra h2
  push Not at h2
  have h3 : 0 < vnorm (E *ᵥ v) := lt_of_le_of_lt (mul_nonneg (mul_nonneg (norm_nonneg _)
    (trNorm_nonneg _)) (vnorm_nonneg _)) h2
  nlinarith

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The channel `X ↦ Tr_g (X) ⊗ m`, with the outside `o` as reference. -/
theorem sum_conj_eq {n : ℕ} {p : Fin n → ℝ} {w : Fin n → Matrix (A × B) g ℂ}
    {m : Matrix (A × B) (A × B) ℂ} (h : ∀ i j u u', ∑ e, (p e : ℂ) * (w e i u * star (w e j u')) =
      if u = u' then m i j else 0) (X : Matrix (o × g) (o × g) ℂ) :
    ∑ e, (p e : ℂ) • (((1 : Matrix o o ℂ) ⊗ₖ w e) * X * ((1 : Matrix o o ℂ) ⊗ₖ w e)ᴴ) =
      matPtrace2 X ⊗ₖ m := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, one_kronecker_conj_apply]
  simp only [mul_mul_conjTranspose_apply, smul_eq_mul, submatrix_apply, kroneckerMap_apply,
    matPtrace2, mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have h1 : ∀ u', ∑ e, (p e : ℂ) * (X (x, u) (y, u') * (w e i u * star (w e j u'))) =
      X (x, u) (y, u') * if u = u' then m i j else 0 := fun u' => by
    rw [← h, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  simp only [h1, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]

variable (g) in
/-- **Eqs. (239)–(241) with a register to be discarded.** Let `m` be a density on `A × B` with
`‖m‖ ≤ e^{-H}`. The channel that discards `g` and puts `m` is a finite average of maps `X ↦ w X w†`.
For every `T` that acts on `o × A`, the matrices `T (1 ⊗ w)` are as close to isometries as the density
`m` predicts, up to `32 ‖T‖² |g|^{3/2} |A| e^{-H/2}`. The family does not depend on `T` and `o`. -/
theorem exists_fresh [Nonempty g] {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) {H : ℝ} (hH : ‖m‖ ≤ Real.exp (-H)) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Matrix (A × B) g ℂ), (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ i j u u', ∑ e, (p e : ℂ) * (w e i u * star (w e j u')) = if u = u' then m i j else 0) ∧
      (∀ e, ∑ i, ∑ u, ‖w e i u‖ ^ 2 = Fintype.card g) ∧
      (∀ {o : Type*} [Fintype o] [DecidableEq o] (T : Matrix (o × A) (o × A) ℂ)
        (X : Matrix (o × g) (o × g) ℂ),
        ∑ e, (p e : ℂ) • ((onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) * X *
          (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e))ᴴ) =
          onBand B T * (matPtrace2 X ⊗ₖ m) * (onBand B T)ᴴ) ∧
      ∀ {o : Type*} [Fintype o] [DecidableEq o] (T : Matrix (o × A) (o × A) ℂ) {ε : ℝ},
        ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * ((onBand B T)ᴴ * onBand B T)) - 1‖ ≤ ε →
        ∀ e, ‖(onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e))ᴴ *
          (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) - 1‖ ≤
          ε + 32 * ‖T‖ ^ 2 * ((Fintype.card g : ℝ) ^ (3 / 2 : ℝ) * Fintype.card A) *
            Real.exp (-H / 2) := by
  obtain ⟨n, p, w, hp0, hp1, hid, hnorm, hb⟩ := exists_columns (g := g) hm htr
  refine ⟨n, p, w, hp0, hp1, hid, hnorm, fun {o} _ _ T X => ?_, fun {o} _ _ T {ε} hε e => ?_⟩
  · rw [← sum_conj_eq hid X, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · set M := matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * ((onBand B T)ᴴ * onBand B T)) with hM
    have h1 := norm_gram_sub_le (o := o) m (w e) T
    rw [← hM] at h1
    have h2 : ‖M ⊗ₖ (1 : Matrix g g ℂ) - 1‖ ≤ ε := by
      have e1 : M ⊗ₖ (1 : Matrix g g ℂ) - 1 = (M - 1) ⊗ₖ (1 : Matrix g g ℂ) := by
        rw [← one_kronecker_one, sub_eq_iff_eq_add, ← add_kronecker, sub_add_cancel]
      rw [e1]
      exact (norm_kronecker_one_le _).trans hε
    have h3 : √‖m‖ ≤ Real.exp (-H / 2) := by
      rw [Real.exp_half]
      exact Real.sqrt_le_sqrt hH
    have h4 : ‖T‖ ^ 2 * trNorm (bandError m (w e)) ≤
        32 * ‖T‖ ^ 2 * ((Fintype.card g : ℝ) ^ (3 / 2 : ℝ) * Fintype.card A) * Real.exp (-H / 2) := by
      have h5 := (hb e).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))
        (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card g)) (3 / 2 : ℝ)))
        (by norm_num : (0 : ℝ) ≤ 32))
      calc _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖T‖)
        _ = _ := by ring
    calc _ = ‖((onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e))ᴴ *
          (onBand B T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) - M ⊗ₖ (1 : Matrix g g ℂ)) +
          (M ⊗ₖ (1 : Matrix g g ℂ) - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by linarith

/-- The input `X ⊗ 1/q` with one more maximally mixed spin next to `g`. -/
def addSpin (q : ℕ) (X : Matrix (o × g) (o × g) ℂ) :
    Matrix (o × (g × Fin q)) (o × (g × Fin q)) ℂ :=
  reindex (Equiv.prodAssoc o g (Fin q)) (Equiv.prodAssoc o g (Fin q))
    (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ)))

omit [Fintype o] [DecidableEq g] [DecidableEq o] in
theorem matPtrace2_addSpin {q : ℕ} (hq : 1 ≤ q) (X : Matrix (o × g) (o × g) ℂ) :
    matPtrace2 (addSpin q X) = matPtrace2 X := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  ext x y
  simp only [matPtrace2, addSpin, reindex_apply, submatrix_apply, Equiv.prodAssoc_symm_apply,
    kroneckerMap_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Fintype.sum_prod_type,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_congr rfl fun u _ => by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hq0, mul_one]

end Fresh

end Insertion

/-! ### Insertion of a fresh inside, Eqs. (239)–(241) -/

namespace Insertion

theorem conj_submatrix {ι κ κ' : Type*} [Fintype κ] [Fintype κ'] (M : Matrix ι κ ℂ)
    (e : κ' ≃ κ) (X : Matrix κ' κ' ℂ) :
    M.submatrix id e * X * (M.submatrix id e)ᴴ = M * X.submatrix e.symm e.symm * Mᴴ := by
  have h : X = (X.submatrix e.symm e.symm).submatrix e e := by simp
  conv_lhs => rw [h]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

theorem nonempty_of_trace {A B : Type*} [Fintype A] [Fintype B] {m : Matrix (A × B) (A × B) ℂ}
    (htr : m.trace = 1) : Nonempty B := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [trace, Fintype.sum_empty] at htr
  exact zero_ne_one htr

end Insertion

section Insert
open Insertion
variable {A B g o : Type*} [Fintype A] [Fintype B] [Fintype g] [Fintype o] [DecidableEq A]
  [DecidableEq B] [DecidableEq g] [DecidableEq o]

/-- **Insertion of a fresh inside with one mixed spin, Eqs. (239)–(241) and Lemma 16.** The inside
`A × B` holds the density `m` with `‖m‖ ≤ e^{-H}`. The matrix `T = T_A ⊗ 1` acts on the outside `o` and on
the band `A` only, and it is close to an isometry on the average over `m`. Then the map
`X ↦ T (Tr_g X ⊗ m) T†`, which discards the register `g`, is a finite average of maps
`X ↦ 𝒲 (X ⊗ 1/q) 𝒲†` with `𝒲 = T (1 ⊗ w)`, and every `𝒲` is close to an isometry. The identity also holds
with spectators `R`, where `onBlocks R Φ` is the map `id ⊗ Φ`. -/
theorem exists_insertion [Nonempty g] {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) {H : ℝ} (hH : ‖m‖ ≤ Real.exp (-H)) {q : ℕ} (hq : 1 ≤ q)
    {T : Matrix (o × (A × B)) (o × (A × B)) ℂ} {TA : Matrix (o × A) (o × A) ℂ} (hT : T = onBand B TA)
    {ε : ℝ} (hε : ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * (Tᴴ * T)) - 1‖ ≤ ε) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Matrix (A × B) (g × Fin q) ℂ)
      (𝒲 : Fin n → Matrix (o × (A × B)) (o × (g × Fin q)) ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, 𝒲 e = T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) ∧
      (∀ X : Matrix (o × g) (o × g) ℂ, ∑ e, (p e : ℂ) • (𝒲 e * addSpin q X * (𝒲 e)ᴴ) =
        T * (matPtrace2 X ⊗ₖ m) * Tᴴ) ∧
      (∀ (R : Type*) [Fintype R] [DecidableEq R] (X : Matrix (R × (o × g)) (R × (o × g)) ℂ),
        ∑ e, (p e : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e) * onBlocks R (addSpin q) X *
          ((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e)ᴴ) = onBlocks R (fun X => T * (matPtrace2 X ⊗ₖ m) * Tᴴ) X) ∧
      ∀ e, ‖(𝒲 e)ᴴ * 𝒲 e - 1‖ ≤ ε + 32 * ‖T‖ ^ 2 *
        (((q : ℝ) * Fintype.card g) ^ (3 / 2 : ℝ) * Fintype.card A) * Real.exp (-H / 2) := by
  subst hT
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  haveI := nonempty_of_trace htr
  obtain ⟨n, p, w, hp0, hp1, -, -, hid, hb⟩ := exists_fresh (g × Fin q) hm htr hH
  have h1 : ∀ X : Matrix (o × g) (o × g) ℂ,
      ∑ e, (p e : ℂ) • ((onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e)) * addSpin q X *
        (onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e))ᴴ) =
        onBand B TA * (matPtrace2 X ⊗ₖ m) * (onBand B TA)ᴴ := fun X => by
    rw [hid TA (addSpin q X), matPtrace2_addSpin hq]
  refine ⟨n, p, w, fun e => onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e), hp0, hp1, fun _ => rfl, h1,
    fun R _ _ X => sum_conj_onBlocks h1 R X, fun e => ?_⟩
  refine (hb TA hε e).trans_eq ?_
  rw [norm_onBand, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (Fintype.card g : ℝ)]

/-- The insertion without a mixed spin: `X ↦ T (Tr_g X ⊗ m) T†` is a finite average of maps
`X ↦ 𝒲 X 𝒲†`. -/
theorem exists_insertion_no_spin [Nonempty g] {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) {H : ℝ} (hH : ‖m‖ ≤ Real.exp (-H))
    {T : Matrix (o × (A × B)) (o × (A × B)) ℂ} {TA : Matrix (o × A) (o × A) ℂ} (hT : T = onBand B TA)
    {ε : ℝ} (hε : ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * (Tᴴ * T)) - 1‖ ≤ ε) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Matrix (A × B) g ℂ)
      (𝒲 : Fin n → Matrix (o × (A × B)) (o × g) ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, 𝒲 e = T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) ∧
      (∀ X : Matrix (o × g) (o × g) ℂ, ∑ e, (p e : ℂ) • (𝒲 e * X * (𝒲 e)ᴴ) =
        T * (matPtrace2 X ⊗ₖ m) * Tᴴ) ∧
      (∀ (R : Type*) [Fintype R] [DecidableEq R] (X : Matrix (R × (o × g)) (R × (o × g)) ℂ),
        ∑ e, (p e : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e) * X * ((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e)ᴴ) =
          onBlocks R (fun X => T * (matPtrace2 X ⊗ₖ m) * Tᴴ) X) ∧
      ∀ e, ‖(𝒲 e)ᴴ * 𝒲 e - 1‖ ≤ ε + 32 * ‖T‖ ^ 2 *
        ((Fintype.card g : ℝ) ^ (3 / 2 : ℝ) * Fintype.card A) * Real.exp (-H / 2) := by
  subst hT
  haveI := nonempty_of_trace htr
  obtain ⟨n, p, w, hp0, hp1, -, -, hid, hb⟩ := exists_fresh g hm htr hH
  refine ⟨n, p, w, fun e => onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e), hp0, hp1, fun _ => rfl, hid TA,
    fun R _ _ X => sum_conj_onBlocks (Ψ := id) (hid TA) R X, ?_⟩
  rw [norm_onBand]
  exact hb TA hε

/-- The insertion with one mixed spin and nothing to discard: `X ↦ T (X ⊗ m) T†` is a finite average of
maps `X ↦ 𝒲 (X ⊗ 1/q) 𝒲†`. -/
theorem exists_insertion_no_garbage {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) {H : ℝ} (hH : ‖m‖ ≤ Real.exp (-H)) {q : ℕ} (hq : 1 ≤ q)
    {T : Matrix (o × (A × B)) (o × (A × B)) ℂ} {TA : Matrix (o × A) (o × A) ℂ} (hT : T = onBand B TA)
    {ε : ℝ} (hε : ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * (Tᴴ * T)) - 1‖ ≤ ε) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → Matrix (A × B) (Fin q) ℂ)
      (𝒲 : Fin n → Matrix (o × (A × B)) (o × Fin q) ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, 𝒲 e = T * ((1 : Matrix o o ℂ) ⊗ₖ w e)) ∧
      (∀ X : Matrix o o ℂ, ∑ e, (p e : ℂ) •
        (𝒲 e * (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) * (𝒲 e)ᴴ) = T * (X ⊗ₖ m) * Tᴴ) ∧
      (∀ (R : Type*) [Fintype R] [DecidableEq R] (X : Matrix (R × o) (R × o) ℂ),
        ∑ e, (p e : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e) *
          onBlocks R (fun X => X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) X *
          ((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e)ᴴ) = onBlocks R (fun X => T * (X ⊗ₖ m) * Tᴴ) X) ∧
      ∀ e, ‖(𝒲 e)ᴴ * 𝒲 e - 1‖ ≤ ε + 32 * ‖T‖ ^ 2 *
        ((q : ℝ) ^ (3 / 2 : ℝ) * Fintype.card A) * Real.exp (-H / 2) := by
  subst hT
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  haveI := nonempty_of_trace htr
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨n, p, w, hp0, hp1, -, -, hid, hb⟩ := exists_fresh (Fin q) hm htr hH
  have h2 : ∀ X : Matrix o o ℂ,
      matPtrace2 (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) = X := fun X => by
    ext x y
    simp only [matPtrace2, kroneckerMap_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  have h1 : ∀ X : Matrix o o ℂ, ∑ e, (p e : ℂ) • ((onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e)) *
      (X ⊗ₖ ((q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e))ᴴ) =
        onBand B TA * (X ⊗ₖ m) * (onBand B TA)ᴴ := fun X => by rw [hid TA, h2]
  refine ⟨n, p, w, fun e => onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e), hp0, hp1, fun _ => rfl, h1,
    fun R _ _ X => sum_conj_onBlocks h1 R X, fun e => ?_⟩
  have := hb TA hε e
  rwa [Fintype.card_fin, ← norm_onBand (B := B) TA] at this

/-- **Eq. (241).** The plain insertion: every column `𝒲 x = T (x ⊗ u)` is close to an isometry. The unit
vectors `u` form an ensemble of `m`. -/
theorem exists_insertion_vectors {m : Matrix (A × B) (A × B) ℂ} (hm : m.PosSemidef)
    (htr : m.trace = 1) {H : ℝ} (hH : ‖m‖ ≤ Real.exp (-H))
    {T : Matrix (o × (A × B)) (o × (A × B)) ℂ} {TA : Matrix (o × A) (o × A) ℂ} (hT : T = onBand B TA)
    {ε : ℝ} (hε : ‖matPtrace2 (((1 : Matrix o o ℂ) ⊗ₖ m) * (Tᴴ * T)) - 1‖ ≤ ε) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (u : Fin n → A × B → ℂ) (𝒲 : Fin n → Matrix (o × (A × B)) o ℂ),
      (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, vnorm (u e) = 1) ∧ m = ∑ e, (p e : ℂ) • ket (u e) ∧
      (∀ e (x : o → ℂ), 𝒲 e *ᵥ x = T *ᵥ fun i => x i.1 * u e i.2) ∧
      (∀ X : Matrix o o ℂ, ∑ e, (p e : ℂ) • (𝒲 e * X * (𝒲 e)ᴴ) = T * (X ⊗ₖ m) * Tᴴ) ∧
      (∀ (R : Type*) [Fintype R] [DecidableEq R] (X : Matrix (R × o) (R × o) ℂ),
        ∑ e, (p e : ℂ) • (((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e) * X * ((1 : Matrix R R ℂ) ⊗ₖ 𝒲 e)ᴴ) =
          onBlocks R (fun X => T * (X ⊗ₖ m) * Tᴴ) X) ∧
      ∀ e, ‖(𝒲 e)ᴴ * 𝒲 e - 1‖ ≤ ε + 32 * ‖T‖ ^ 2 * Fintype.card A * Real.exp (-H / 2) := by
  subst hT
  haveI := nonempty_of_trace htr
  obtain ⟨n, p, w, hp0, hp1, hent, hnorm, hid, hb⟩ := exists_fresh Unit hm htr hH
  -- drop the trivial register
  let E : o ≃ o × Unit := (Equiv.prodUnique o Unit).symm
  let M : Fin n → Matrix (o × (A × B)) (o × Unit) ℂ := fun e =>
    onBand B TA * ((1 : Matrix o o ℂ) ⊗ₖ w e)
  have h1 : ∀ X : Matrix o o ℂ, ∑ e, (p e : ℂ) • ((M e).submatrix id E * X * ((M e).submatrix id E)ᴴ) =
      onBand B TA * (X ⊗ₖ m) * (onBand B TA)ᴴ := fun X => by
    have h2 : matPtrace2 (X.submatrix E.symm E.symm) = X := by
      ext x y
      simp only [matPtrace2, submatrix_apply, Fintype.sum_unique]
      rfl
    have h3 := hid TA (X.submatrix E.symm E.symm)
    rw [h2] at h3
    rw [← h3]
    exact sum_congr rfl fun e _ => by rw [conj_submatrix]
  refine ⟨n, p, fun e i => w e i (), fun e => (M e).submatrix id E, hp0, hp1, fun e => ?_, ?_,
    fun e x => ?_, h1, fun R _ _ X => sum_conj_onBlocks (Ψ := id) h1 R X, fun e => ?_⟩
  · have h2 := hnorm e
    simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one] at h2
    refine (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp ?_
    rw [vnorm_sq]
    exact h2
  · ext i j
    have h2 := hent i j () ()
    rw [if_pos rfl] at h2
    rw [← h2]
    simp only [Matrix.sum_apply, Matrix.smul_apply, ket, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  · have h2 : (M e).submatrix id E *ᵥ x = M e *ᵥ (x ∘ E.symm) := by
      funext i
      simp only [mulVec, dotProduct, submatrix_apply, id]
      rw [← E.sum_comp]
      exact sum_congr rfl fun y _ => by rw [Function.comp_apply, Equiv.symm_apply_apply]
    rw [h2]
    simp only [M]
    rw [← mulVec_mulVec]
    congr 1
    funext ⟨y, i⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul,
      one_mul, zero_mul, Fintype.sum_unique, sum_ite_eq, mem_univ, if_true]
    exact mul_comm _ _
  · have h2 : ((M e).submatrix id E)ᴴ * (M e).submatrix id E - 1 = ((M e)ᴴ * M e - 1).submatrix E E := by
      rw [conjTranspose_submatrix, ← submatrix_mul _ _ E id E Function.bijective_id]
      ext x y
      simp only [Matrix.sub_apply, submatrix_apply, one_apply, E.injective.eq_iff]
    rw [h2]
    refine (norm_submatrix_le _ E.injective E.injective).trans ((hb TA hε e).trans_eq ?_)
    rw [norm_onBand, Fintype.card_unit, Nat.cast_one, Real.one_rpow, one_mul]

end Insert

namespace Insertion

/-! ### Gram matching with an isometry -/

section Gram
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Lemma 23 if `L` is an isometry: a matrix `M` that is close to an isometry is `B W L`. -/
theorem gram_match_one {L M : Matrix n m ℂ} (hL : Lᴴ * L = 1) {η : ℝ} (hM : ‖Mᴴ * M - 1‖ ≤ η)
    (hη : η ≤ 1 / 2) : ∃ B Binv W : Matrix n n ℂ, W ∈ unitary (Matrix n n ℂ) ∧ B * Binv = 1 ∧
      Binv * B = 1 ∧ M = B * W * L ∧ ‖B - 1‖ + ‖Binv - 1‖ ≤ 6 * η := by
  have h1 : GramBounds L := fun v => by
    have h2 : vnorm (L *ᵥ v) ^ 2 = vnorm v ^ 2 := by rw [← quad_gram, hL, quad_one]
    have := sq_nonneg (vnorm v)
    constructor <;> linarith
  have h2 : GramBounds M := fun v => by
    have h3 := (abs_quad_le (Mᴴ * M - 1) v).trans
      (mul_le_mul_of_nonneg_right (hM.trans hη) (sq_nonneg (vnorm v)))
    rw [quad_sub, quad_gram, quad_one] at h3
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    have := sq_nonneg (vnorm v)
    constructor <;> linarith
  exact gram_match h1 h2 (by rwa [hL, norm_sub_rev])

/-- An orthogonal projection is `J J†` for an isometry `J`. -/
theorem exists_isometry_of_proj {Q : Matrix n n ℂ} (hQ : IsProj Q) :
    ∃ (s : Finset n) (J : Matrix n s ℂ), Jᴴ * J = 1 ∧ J * Jᴴ = Q := by
  have hh : Q.IsHermitian := hQ.adj
  set U : Matrix n n ℂ := (hh.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  -- the eigenvalues are zero or one
  have heig : ∀ i, hh.eigenvalues i = 0 ∨ hh.eigenvalues i = 1 := by
    intro i
    have h1 := mulVec_eigvec hh i
    have h2 : (Q * Q) *ᵥ eigvec hh i = ((hh.eigenvalues i * hh.eigenvalues i : ℝ) : ℂ) •
        eigvec hh i := by
      rw [← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul, Complex.ofReal_mul]
    rw [hQ.sq, h1] at h2
    have h3 : hh.eigenvalues i = hh.eigenvalues i * hh.eigenvalues i := by
      have h4 := congrArg (fun z => (star (eigvec hh i) ⬝ᵥ z).re) h2
      simp only [dotProduct_smul, star_dotProduct_self, vnorm_eigvec] at h4
      simpa using h4
    have h4 : hh.eigenvalues i * (hh.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let s : Finset n := univ.filter fun i => hh.eigenvalues i ≠ 0
  refine ⟨s, U.submatrix id (fun i : s => (i : n)), ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hU1,
      submatrix_one _ Subtype.val_injective]
  · conv_rhs => rw [← hermFn_eq_spectral hh]
    ext i j
    simp only [hermFn, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      if_true, conjTranspose_apply, submatrix_apply, id]
    rw [Finset.sum_coe_sort s fun k => U i k * star (U j k), sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · simp [hU, (heig k).resolve_left h]
    · simp [not_not.mp h]

end Gram

/-! ### Blank sites -/

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D D' P : Finset V} {a : Word V q}

/-- The projector `|a⟩⟨a|` onto the letters of the word `a` on the sites of `D`, with the identity on
the other sites. -/
def blank (D : Finset V) (a : Word V q) : Op V q := diagonal fun i => if AgreeOn D i a then 1 else 0

omit [Fintype V] in
theorem agreeOn_union {i j : Word V q} : AgreeOn (D ∪ D') i j ↔ AgreeOn D i j ∧ AgreeOn D' i j := by
  simp only [AgreeOn, mem_union, or_imp, forall_and]

theorem blank_apply (D : Finset V) (a i j : Word V q) :
    blank D a i j = if i = j ∧ AgreeOn D i a then 1 else 0 := by
  rw [blank, diagonal_apply, ite_and]

theorem supportedOn_blank (D : Finset V) (a : Word V q) : SupportedOn D (blank D a) where
  zero i j h := by
    rw [blank_apply]
    refine if_neg ?_
    rintro ⟨rfl, -⟩
    exact h (AgreeOff.refl D i)
  same i j i' j' h h' hi hj := by
    rw [blank_apply, blank_apply]
    refine if_congr ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩ rfl rfl
    · exact h'.eq_of_agreeOn (hi.symm.trans (e.1 ▸ hj))
    · exact hi.symm.trans e.2
    · exact h.eq_of_agreeOn (hi.trans (e.1 ▸ hj.symm))
    · exact hi.trans e.2

theorem blank_mul_blank (D D' : Finset V) (a : Word V q) :
    blank D a * blank D' a = blank (D ∪ D') a := by
  rw [blank, blank, blank, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : AgreeOn D i a <;> by_cases h' : AgreeOn D' i a <;> simp [h, h', agreeOn_union]

theorem blank_isProj (D : Finset V) (a : Word V q) : IsProj (blank D a) where
  sq := by rw [blank_mul_blank, union_self]
  adj := by
    rw [blank, diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply, apply_ite star, star_one, star_zero]

theorem blank_empty (a : Word V q) : blank ∅ a = 1 := by
  rw [blank, ← diagonal_one]
  congr 1
  funext i
  exact if_pos fun x hx => absurd hx (notMem_empty x)

/-- With all sites blank the projector is the basis state of the word. -/
theorem blank_univ (a : Word V q) : blank univ a = wordState a := by
  ext i j
  rw [blank_apply, wordState, single_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have : i = a := funext fun x => h.2 x (mem_univ x)
    exact ⟨this.symm, (h.1 ▸ this).symm⟩
  · exact ⟨h.1.symm.trans h.2, fun x _ => by rw [h.1]⟩

/-! ### From a near-isometry to gates -/

/-- **Section 11.4, the column as a local operation.** Let `Q` be a projection on the patch `P`, for
instance the projector onto blank sites or onto a code space. If `M` acts on `P`, vanishes on the
complement of `Q` and has a Gram matrix within `η ≤ 1/2` of `Q`, then `M = B W Q` with a unitary `W` and a
weak change `B` on `P`. -/
theorem exists_gates_of_proj [NeZero q] {Q M : Op V q} (hQ : IsProj Q) (hQP : SupportedOn P Q)
    (hMP : SupportedOn P M) (hMQ : M * Q = M) {η : ℝ} (hη : ‖Mᴴ * M - Q‖ ≤ η) (hη2 : η ≤ 1 / 2) :
    ∃ b w : Gate V q, b.supp = P ∧ w.supp = P ∧ w.IsUnitary ∧ b.size ≤ 6 * η ∧ M = b.op * w.op * Q := by
  set Q' := restrict P Q with hQ'
  set M' := restrict P M with hM'
  have eQ : embed P Q' = Q := embed_restrict hQP
  have eM : embed P M' = M := embed_restrict hMP
  have hQ'p : IsProj Q' := by
    constructor
    · rw [hQ', ← restrict_embed_mul, embed_restrict hQP, hQ.sq]
    · rw [hQ', ← restrict_conjTranspose, hQ.adj]
  have hMQ' : M' * Q' = M' := by
    rw [hM', hQ', ← restrict_embed_mul, embed_restrict hMP, hMQ]
  have hgram : ‖M'ᴴ * M' - Q'‖ ≤ η := by
    have h1 : M'ᴴ * M' - Q' = restrict P (Mᴴ * M - Q) := by
      rw [map_sub, ← eM, ← embed_conjTranspose, ← map_mul, restrict_embed]
    rw [h1]
    exact (norm_restrict_le _ _).trans hη
  obtain ⟨s, J, hJ, hJQ⟩ := exists_isometry_of_proj hQ'p
  have hJn : ‖J‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self J
    have h2 : ‖(1 : Matrix s s ℂ)‖ ≤ 1 := norm_one_submatrix_le Function.injective_id
    rw [hJ] at h1
    nlinarith [norm_nonneg J]
  have hN : ‖(M' * J)ᴴ * (M' * J) - 1‖ ≤ η := by
    have h1 : (M' * J)ᴴ * (M' * J) - 1 = Jᴴ * (M'ᴴ * M' - Q') * J := by
      have h2 : Jᴴ * Q' * J = 1 := by
        rw [← hJQ]
        calc Jᴴ * (J * Jᴴ) * J = (Jᴴ * J) * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hJ, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hJn).trans ((l2_opNorm_mul _ _).trans ?_)
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) hJn).trans hgram
  obtain ⟨B, Binv, W, hW, hB, hB', hMB, hsize⟩ := gram_match_one hJ hN hη2
  have hM'eq : M' = B * W * Q' := by
    calc M' = M' * J * Jᴴ := by rw [Matrix.mul_assoc, hJQ, hMQ']
      _ = B * W * Q' := by rw [hMB, Matrix.mul_assoc _ J, hJQ]
  obtain ⟨b, hb, hbB, hbs⟩ := exists_gate_embed P hB
  refine ⟨b, Gate.ofUnitary P (embed P W) (supportedOn_embed _ _) (embed_mem_unitary_iff.mpr hW), hb,
    rfl, Gate.isUnitary_ofUnitary .., hbs.trans hsize, ?_⟩
  change M = b.op * embed P W * Q
  rw [hbB, ← map_mul, ← eQ, ← map_mul, ← hM'eq, eM]

/-- `exists_gates_of_proj` for blank sites. -/
theorem exists_gates_of_blank [NeZero q] (hD : D ⊆ P) {M : Op V q} (hMP : SupportedOn P M)
    (hMa : M * blank D a = M) {η : ℝ} (hη : ‖Mᴴ * M - blank D a‖ ≤ η) (hη2 : η ≤ 1 / 2) :
    ∃ b w : Gate V q, b.supp = P ∧ w.supp = P ∧ w.IsUnitary ∧ b.size ≤ 6 * η ∧
      M = b.op * w.op * blank D a :=
  exists_gates_of_proj (blank_isProj D a) ((supportedOn_blank D a).mono hD) hMP hMa hη hη2

/-- The product `X |a⟩⟨a|_D` for an operator `X` off `D` is a compression. -/
theorem blank_mul_mul_blank {X : Op V q} (hX : SupportedOn Dᶜ X) :
    blank D a * X * blank D a = X * blank D a := by
  rw [(supportedOn_blank D a).mul_comm hX disjoint_compl_right, Matrix.mul_assoc, (blank_isProj D a).sq]

/-- A matrix `M = G |a⟩⟨a|_D` acts on the input `X ⊗ |a⟩⟨a|_D` like `G`. -/
theorem conj_eq_of_blank {X M G : Op V q} (hX : SupportedOn Dᶜ X) (hM : M = G * blank D a) :
    M * X * Mᴴ = G * (X * blank D a) * Gᴴ := by
  rw [hM, conjTranspose_mul, (blank_isProj D a).adj, ← blank_mul_mul_blank hX]
  simp only [Matrix.mul_assoc]

theorem sdiff_subset_compl (P D : Finset V) : P \ D ⊆ Dᶜ := fun _ hx =>
  mem_compl.mpr (mem_sdiff.mp hx).2

/-- The matrix `𝒲 ⊗ 1`. Here `𝒲` maps the configurations of the sites `P \ D` to those of the patch `P`,
and `1` is the identity on the sites outside `P`. The columns are indexed by the words on `Dᶜ`, which
consists of `P \ D` and the sites outside `P`. -/
def column (P D : Finset V) (𝒲 : Matrix (P → Fin q) ((P \ D : Finset V) → Fin q) ℂ) :
    Matrix (Word V q) ((Dᶜ : Finset V) → Fin q) ℂ :=
  of fun i j => if ∀ x : (Dᶜ : Finset V), (x : V) ∉ P → i x = j x then
    𝒲 (P.restrict i) (fun x => j ⟨x, sdiff_subset_compl P D x.2⟩) else 0

/-- The isometry that puts the letters of `a` on the sites of `D`. -/
def blankColumn (D : Finset V) (a : Word V q) : Matrix (Word V q) ((Dᶜ : Finset V) → Fin q) ℂ :=
  of fun i j => if i = Function.updateFinset a Dᶜ j then 1 else 0

/-- `B ⊗ 1` times `𝒲 ⊗ 1`. -/
theorem embed_mul_column (B : Matrix (P → Fin q) (P → Fin q) ℂ)
    (𝒲 : Matrix (P → Fin q) ((P \ D : Finset V) → Fin q) ℂ) :
    embed P B * column P D 𝒲 = column P D (B * 𝒲) := by
  ext i j
  rw [Matrix.mul_apply, sum_agreeOff (Z := P) i _ fun k hk => by rw [embed_apply, if_neg hk, zero_mul]]
  have h1 : ∀ w : P → Fin q, (∀ x : (Dᶜ : Finset V), (x : V) ∉ P →
      Function.updateFinset i P w x = j x) ↔ ∀ x : (Dᶜ : Finset V), (x : V) ∉ P → i x = j x :=
    fun w => forall₂_congr fun x hx => by simp [Function.updateFinset, hx]
  simp only [column, of_apply, h1, embed_apply, Function.restrict_updateFinset,
    if_pos (agreeOff_updateFinset i _), mul_ite, mul_zero, Matrix.mul_apply]
  split_ifs
  · rfl
  · exact sum_const_zero

theorem blankColumn_conj (D : Finset V) (a : Word V q) (X : Matrix ((Dᶜ : Finset V) → Fin q)
    ((Dᶜ : Finset V) → Fin q) ℂ) :
    blankColumn D a * X * (blankColumn D a)ᴴ = embed Dᶜ X * blank D a := by
  have h1 : ∀ (i : Word V q) (j : (Dᶜ : Finset V) → Fin q), i = Function.updateFinset a Dᶜ j ↔
      AgreeOn D i a ∧ Dᶜ.restrict i = j := by
    intro i j
    constructor
    · rintro rfl
      refine ⟨fun x hx => ?_, Function.restrict_updateFinset _ _⟩
      simp [Function.updateFinset, hx]
    · rintro ⟨h, rfl⟩
      funext x
      by_cases hx : x ∈ D
      · simp [Function.updateFinset, hx, h x hx]
      · simp [Function.updateFinset, hx]
  ext i j
  rw [mul_mul_conjTranspose_apply, blank, mul_diagonal, embed_apply]
  simp only [blankColumn, of_apply, h1]
  by_cases hi : AgreeOn D i a
  · by_cases hj : AgreeOn D j a
    · have hij : AgreeOff Dᶜ i j := agreeOff_compl.mpr (hi.trans hj.symm)
      simp [hi, hj, hij]
    · simp [hj]
  · by_cases hj : AgreeOn D j a
    · have hij : ¬ AgreeOff Dᶜ i j := fun h => hi ((agreeOff_compl.mp h).trans hj)
      simp [hi, hij]
    · simp [hj]

/-- The words `c s` on `D`, put next to the configurations of `P \ D`, as an isometry on the patch. -/
theorem exists_blankColumn (hD : D ⊆ P) {κ : Type*} [DecidableEq κ] {c : κ → Word V q}
    (hc : ∀ s s', AgreeOn D (c s) (c s') → s = s') :
    ∃ J : Matrix (P → Fin q) (((P \ D : Finset V) → Fin q) × κ) ℂ, Jᴴ * J = 1 ∧
      ∀ s, column P D (J.submatrix id fun y => (y, s)) = blankColumn D (c s) := by
  let f : ((P \ D : Finset V) → Fin q) × κ → P → Fin q := fun y =>
    P.restrict (Function.updateFinset (c y.2) (P \ D) y.1)
  have hf : Function.Injective f := by
    rintro ⟨y, s⟩ ⟨y', s'⟩ h
    have h1 : s = s' := hc s s' fun x hx => by
      have h1 := congrFun h ⟨x, hD hx⟩
      simpa [f, Function.updateFinset, hx] using h1
    subst h1
    refine Prod.ext (funext fun x => ?_) rfl
    have h1 := congrFun h ⟨x, (mem_sdiff.mp x.2).1⟩
    simpa [f, Function.updateFinset, mem_sdiff.mp x.2] using h1
  refine ⟨(1 : Matrix (P → Fin q) (P → Fin q) ℂ).submatrix id f, ?_, fun s => ?_⟩
  · rw [conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ f id f Function.bijective_id, Matrix.one_mul, submatrix_one _ hf]
  · ext i j
    simp only [column, blankColumn, of_apply, submatrix_apply, id, one_apply, ← ite_and]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · obtain ⟨h1, h2⟩ := h
      funext x
      by_cases hx : x ∈ P
      · have h3 := congrFun h2 ⟨x, hx⟩
        by_cases hxD : x ∈ D
        · simpa [f, Function.updateFinset, hxD] using h3
        · simpa [f, Function.updateFinset, hxD, hx] using h3
      · have hxD : x ∉ D := fun h => hx (hD h)
        have h3 := h1 ⟨x, mem_compl.mpr hxD⟩ hx
        simpa [Function.updateFinset, hxD] using h3
    · rintro rfl
      refine ⟨fun x hx => ?_, ?_⟩
      · simp [Function.updateFinset]
      · funext x
        by_cases hxD : (x : V) ∈ D
        · simp [f, Function.updateFinset, hxD]
        · simp [f, Function.updateFinset, hxD]

/-- Section 11.4 with one more register `κ` at the input, which the words `c s` store on the sites of
`D`. One pair of gates serves all values `s` of the register. -/
theorem exists_gates_of_code [NeZero q] (hD : D ⊆ P) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → Word V q} (hc : ∀ s s', AgreeOn D (c s) (c s') → s = s')
    {𝒲 : Matrix (P → Fin q) (((P \ D : Finset V) → Fin q) × κ) ℂ} {η : ℝ}
    (hη : ‖𝒲ᴴ * 𝒲 - 1‖ ≤ η) (hη2 : η ≤ 1 / 2) :
    ∃ b w : Gate V q, b.supp = P ∧ w.supp = P ∧ w.IsUnitary ∧ b.size ≤ 6 * η ∧
      ∀ s, column P D (𝒲.submatrix id fun y => (y, s)) = b.op * w.op * blankColumn D (c s) := by
  obtain ⟨J, hJ, hJa⟩ := exists_blankColumn hD hc
  obtain ⟨B, Binv, W, hW, hB, hB', hWB, hsize⟩ := gram_match_one hJ hη hη2
  obtain ⟨b, hb, hbB, hbs⟩ := exists_gate_embed P hB
  refine ⟨b, Gate.ofUnitary P (embed P W) (supportedOn_embed _ _) (embed_mem_unitary_iff.mpr hW), hb,
    rfl, Gate.isUnitary_ofUnitary .., hbs.trans hsize, fun s => ?_⟩
  change _ = b.op * embed P W * blankColumn D (c s)
  rw [hWB, hbB, ← hJa, ← map_mul, embed_mul_column]
  rfl

/-- The average over the letter at one site of a blank word. -/
theorem sum_blank_update {x₀ : V} (hx₀ : x₀ ∈ D) (a : Word V q) :
    ∑ s, blank D (Function.update a x₀ s) = blank (D.erase x₀) a := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [blank_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ∀ s, AgreeOn D i (Function.update a x₀ s) ↔ i x₀ = s ∧ AgreeOn (D.erase x₀) i a := by
      intro s
      constructor
      · intro h
        refine ⟨by simpa using h x₀ hx₀, fun x hx => ?_⟩
        have := h x (mem_of_mem_erase hx)
        rwa [Function.update_of_ne (ne_of_mem_erase hx)] at this
      · rintro ⟨h, h'⟩ x hx
        rcases eq_or_ne x x₀ with rfl | hne
        · rw [Function.update_self, h]
        · rw [Function.update_of_ne hne]
          exact h' x (mem_erase.mpr ⟨hne, hx⟩)
    simp only [true_and, h1, ite_and, sum_ite_eq, mem_univ, if_true]
  · simp [hij]

end Words

end Insertion

/-! ### From a near-isometry to local gates -/

section Gates
open Insertion
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {D P : Finset V}

/-- **Section 11.4, from a near-isometry to local gates.** On the patch `P` the sites `D` are blank at the
input: they hold the letters of a prescribed word `a`. Let `𝒲` map the configurations of `P \ D` to those
of `P`, with `‖𝒲† 𝒲 - 1‖ ≤ η ≤ 1/2`. Then there are a weak gate `b` and a unitary gate `w` on `P` such
that, for every operator `X` off `D`, the action of `𝒲` on the sites `P \ D` of `X`, with the identity
elsewhere, is that of `b w` on `X ⊗ |a⟩⟨a|_D`. -/
theorem exists_gates_of_isometry (hD : D ⊆ P) (a : Word V q)
    {𝒲 : Matrix (P → Fin q) ((P \ D : Finset V) → Fin q) ℂ} {η : ℝ} (hη : ‖𝒲ᴴ * 𝒲 - 1‖ ≤ η)
    (hη2 : η ≤ 1 / 2) :
    ∃ b w : Gate V q, b.supp = P ∧ w.supp = P ∧ w.IsUnitary ∧ b.size ≤ 6 * η ∧
      ∀ X : Op V q, SupportedOn Dᶜ X → column P D 𝒲 * restrict Dᶜ X * (column P D 𝒲)ᴴ =
        b.op * w.op * (X * blank D a) * (b.op * w.op)ᴴ := by
  have h1 : (𝒲.submatrix id (Prod.fst : _ × Unit → _))ᴴ * 𝒲.submatrix id (Prod.fst : _ × Unit → _) - 1 =
      (𝒲ᴴ * 𝒲 - 1).submatrix Prod.fst Prod.fst := by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id]
    ext x y
    simp only [Matrix.sub_apply, submatrix_apply, one_apply, Prod.ext_iff, and_true]
  have h2 : Function.Injective (Prod.fst : ((P \ D : Finset V) → Fin q) × Unit → _) :=
    fun x y h => Prod.ext h rfl
  obtain ⟨b, w, hb, hw, hwu, hbs, h⟩ := exists_gates_of_code hD (c := fun _ : Unit => a)
    (fun _ _ _ => rfl) (by rw [h1]; exact (norm_submatrix_le _ h2 h2).trans hη) hη2
  refine ⟨b, w, hb, hw, hwu, hbs, fun X hX => ?_⟩
  have h3 : column P D 𝒲 = b.op * w.op * blankColumn D a := h ()
  have h4 := blankColumn_conj D a (restrict Dᶜ X)
  rw [embed_restrict hX] at h4
  rw [h3, ← h4, conjTranspose_mul (b.op * w.op)]
  simp only [Matrix.mul_assoc]

/-- The same if one site `x₀` of `D` holds the maximally mixed spin instead of a letter. Now `𝒲` has one
more spin at the input. On the left it acts on `X ⊗ 1/q`, which is the average over the letters `s` of
that spin. On the right `q⁻¹ X |a⟩⟨a|` with the blank sites `D.erase x₀` is the tensor product of `X`,
of `1/q` at `x₀` and of the blank letters. -/
theorem exists_gates_of_isometry_mixed (hD : D ⊆ P) {x₀ : V} (hx₀ : x₀ ∈ D) (a : Word V q)
    {𝒲 : Matrix (P → Fin q) (((P \ D : Finset V) → Fin q) × Fin q) ℂ} {η : ℝ}
    (hη : ‖𝒲ᴴ * 𝒲 - 1‖ ≤ η) (hη2 : η ≤ 1 / 2) :
    ∃ b w : Gate V q, b.supp = P ∧ w.supp = P ∧ w.IsUnitary ∧ b.size ≤ 6 * η ∧
      ∀ X : Op V q, SupportedOn Dᶜ X →
        ∑ s, (q : ℂ)⁻¹ • (column P D (𝒲.submatrix id fun y => (y, s)) * restrict Dᶜ X *
          (column P D (𝒲.submatrix id fun y => (y, s)))ᴴ) =
        b.op * w.op * ((q : ℂ)⁻¹ • X * blank (D.erase x₀) a) * (b.op * w.op)ᴴ := by
  obtain ⟨b, w, hb, hw, hwu, hbs, h⟩ := exists_gates_of_code hD
    (c := fun s : Fin q => Function.update a x₀ s)
    (fun s s' h => by simpa using h x₀ hx₀) hη hη2
  refine ⟨b, w, hb, hw, hwu, hbs, fun X hX => ?_⟩
  rw [← sum_blank_update hx₀, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have h4 := blankColumn_conj D (Function.update a x₀ s) (restrict Dᶜ X)
  rw [embed_restrict hX] at h4
  rw [h s, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← h4, conjTranspose_mul (b.op * w.op)]
  simp only [Matrix.mul_assoc]

end Gates

namespace Insertion

/-! ### The insertion on spins -/

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {N A G O D P : Finset V} {a : Word V q}

/-- Words on `N` as pairs of words on `A` and on `N \ A`. -/
def joinWords (hA : A ⊆ N) : (A → Fin q) × ((N \ A : Finset V) → Fin q) ≃ (N → Fin q) where
  toFun z x := if h : (x : V) ∈ A then z.1 ⟨x, h⟩ else z.2 ⟨x, mem_sdiff.mpr ⟨x.2, h⟩⟩
  invFun z := (fun x => z ⟨x, hA x.2⟩, fun x => z ⟨x, (mem_sdiff.mp x.2).1⟩)
  left_inv z := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · exact dif_pos x.2
    · exact dif_neg (mem_sdiff.mp x.2).2
  right_inv z := by
    funext x
    by_cases h : (x : V) ∈ A
    · exact dif_pos h
    · exact dif_neg h

/-- Words on `V` as triples of words on `Nᶜ`, on `A` and on `N \ A`. -/
def cutWords (hA : A ⊆ N) : ((Nᶜ : Finset V) → Fin q) ×
    ((A → Fin q) × ((N \ A : Finset V) → Fin q)) ≃ Word V q :=
  ((Equiv.prodCongr (Equiv.refl _) (joinWords hA)).trans (Equiv.prodComm _ _)).trans (split N)

theorem cutWords_apply (hA : A ⊆ N) (y : (Nᶜ : Finset V) → Fin q)
    (z : (A → Fin q) × ((N \ A : Finset V) → Fin q)) :
    cutWords hA (y, z) = split N (joinWords hA z, y) := rfl

theorem cutWords_symm_apply (hA : A ⊆ N) (i : Word V q) :
    (cutWords hA).symm i = (Nᶜ.restrict i, (joinWords hA).symm (N.restrict i)) := rfl

/-- The word with the letters `y` off `N`, `u` on `G` and those of `a` on `N \ G`. -/
def fillWord (N G : Finset V) (a : Word V q) (z : ((Nᶜ : Finset V) → Fin q) × (G → Fin q)) :
    Word V q := split N (N.restrict (Function.updateFinset a G z.2), z.1)

theorem eq_fillWord_iff (hG : G ⊆ N) (i : Word V q) (y : (Nᶜ : Finset V) → Fin q) (u : G → Fin q) :
    i = fillWord N G a (y, u) ↔ Nᶜ.restrict i = y ∧ G.restrict i = u ∧ AgreeOn (N \ G) i a := by
  constructor
  · rintro rfl
    refine ⟨restrict_compl_split, funext fun x => ?_, fun x hx => ?_⟩
    · change split N _ (x : V) = _
      rw [split_apply_mem (hG x.2)]
      simp [Function.updateFinset]
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
      rw [fillWord, split_apply_mem h1]
      simp [Function.updateFinset, h2]
  · rintro ⟨rfl, rfl, h⟩
    funext x
    by_cases hx : x ∈ N
    · rw [fillWord, split_apply_mem hx]
      by_cases hxG : x ∈ G
      · simp [Function.updateFinset, hxG]
      · simp [Function.updateFinset, hxG, h x (mem_sdiff.mpr ⟨hx, hxG⟩)]
    · rw [fillWord, split_apply_notMem hx]
      rfl

theorem fillWord_injective (hG : G ⊆ N) : Function.Injective (fillWord (q := q) N G a) := by
  rintro ⟨y, u⟩ ⟨y', u'⟩ h
  obtain ⟨h1, h2, -⟩ := (eq_fillWord_iff hG _ y' u').mp h
  obtain ⟨h3, h4, -⟩ := (eq_fillWord_iff (a := a) hG _ y u).mp rfl
  exact Prod.ext (h3.symm.trans h1) (h4.symm.trans h2)

/-- The isometry that puts the letters of `a` on `N \ G`. -/
def fill (N G : Finset V) (a : Word V q) :
    Matrix (Word V q) (((Nᶜ : Finset V) → Fin q) × (G → Fin q)) ℂ :=
  (1 : Op V q).submatrix id (fillWord N G a)

theorem fill_gram (hG : G ⊆ N) : (fill N G a)ᴴ * fill N G a = 1 := by
  rw [fill, conjTranspose_submatrix, conjTranspose_one,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
    submatrix_one _ (fillWord_injective hG)]

theorem fill_mul_conjTranspose (hG : G ⊆ N) : fill N G a * (fill N G a)ᴴ = blank (N \ G) a := by
  ext i j
  have h1 : ∀ z, (if i = fillWord N G a z then (1 : ℂ) else 0) *
      (if j = fillWord N G a z then (1 : ℂ) else 0) =
      if z = (Nᶜ.restrict i, G.restrict i) then (if i = j ∧ AgreeOn (N \ G) i a then 1 else 0) else 0 := by
    rintro ⟨y, u⟩
    by_cases hz : (y, u) = (Nᶜ.restrict i, G.restrict i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
      rw [if_pos rfl]
      by_cases hi : AgreeOn (N \ G) i a
      · have h2 : i = fillWord N G a (Nᶜ.restrict i, G.restrict i) :=
          (eq_fillWord_iff hG _ _ _).mpr ⟨rfl, rfl, hi⟩
        rw [if_pos h2, one_mul]
        exact if_congr ⟨fun h => ⟨h2.trans h.symm, hi⟩, fun h => h.1 ▸ h2⟩ rfl rfl
      · rw [if_neg fun h => hi ((eq_fillWord_iff hG _ _ _).mp h).2.2, zero_mul,
          if_neg fun h => hi h.2]
    · rw [if_neg hz, if_neg fun h => hz ?_, zero_mul]
      obtain ⟨h1, h2, -⟩ := (eq_fillWord_iff hG _ _ _).mp h
      rw [h1, h2]
  have h2 : ∀ z, fill N G a i z * (fill N G a)ᴴ z j = if z = (Nᶜ.restrict i, G.restrict i) then
      (if i = j ∧ AgreeOn (N \ G) i a then 1 else 0) else 0 := fun z => by
    rw [← h1 z]
    simp only [fill, conjTranspose_apply, submatrix_apply, id, one_apply, apply_ite star, star_one,
      star_zero]
    congr
  rw [Matrix.mul_apply, blank_apply, sum_congr rfl fun z _ => h2 z, sum_ite_eq', if_pos (mem_univ _)]

theorem fill_conj (X : Op V q) : (fill N G a)ᴴ * X * fill N G a =
    X.submatrix (fillWord N G a) (fillWord N G a) := by
  rw [fill, conjTranspose_submatrix, conjTranspose_one]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem cutWords_apply_notMem (hA : A ⊆ N) {y : (Nᶜ : Finset V) → Fin q}
    {z : (A → Fin q) × ((N \ A : Finset V) → Fin q)} {x : V} (hx : x ∉ N) :
    cutWords hA (y, z) x = y ⟨x, mem_compl.mpr hx⟩ := by
  rw [cutWords_apply, split_apply_notMem hx]

theorem cutWords_apply_band (hA : A ⊆ N) {y : (Nᶜ : Finset V) → Fin q}
    {z : (A → Fin q) × ((N \ A : Finset V) → Fin q)} {x : V} (hx : x ∈ A) :
    cutWords hA (y, z) x = z.1 ⟨x, hx⟩ := by
  rw [cutWords_apply, split_apply_mem (hA hx)]
  exact dif_pos hx

theorem cutWords_apply_rest (hA : A ⊆ N) {y : (Nᶜ : Finset V) → Fin q}
    {z : (A → Fin q) × ((N \ A : Finset V) → Fin q)} {x : V} (hx : x ∈ N \ A) :
    cutWords hA (y, z) x = z.2 ⟨x, hx⟩ := by
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
  rw [cutWords_apply, split_apply_mem h1]
  exact dif_neg h2

/-- An operator that meets `N` in the band `A` only, as a matrix on the words on `Nᶜ` and on `A`. -/
def bandPart (hA : A ⊆ N) (a : Word V q) (T : Op V q) :
    Matrix (((Nᶜ : Finset V) → Fin q) × (A → Fin q)) (((Nᶜ : Finset V) → Fin q) × (A → Fin q)) ℂ :=
  T.submatrix (fun z => cutWords hA (z.1, (z.2, fun x => a x)))
    fun z => cutWords hA (z.1, (z.2, fun x => a x))

theorem norm_bandPart_le (hA : A ⊆ N) (a : Word V q) (T : Op V q) : ‖bandPart hA a T‖ ≤ ‖T‖ := by
  have h : Function.Injective fun z : ((Nᶜ : Finset V) → Fin q) × (A → Fin q) =>
      cutWords hA (z.1, (z.2, fun x : (N \ A : Finset V) => a x)) := by
    rintro ⟨y, u⟩ ⟨y', u'⟩ h
    have := (cutWords hA).injective h
    simpa using this
  exact norm_submatrix_le _ h h

theorem submatrix_cutWords (hA : A ⊆ N) (hO : Disjoint O N) (a : Word V q) {T : Op V q}
    (hT : SupportedOn (O ∪ A) T) : T.submatrix (cutWords hA) (cutWords hA) =
      onBand ((N \ A : Finset V) → Fin q) (bandPart hA a T) := by
  ext ⟨y, u, v⟩ ⟨y', u', v'⟩
  rw [submatrix_apply, onBand_apply]
  split_ifs with h
  · subst h
    have hoff : ∀ v : (N \ A : Finset V) → Fin q, ∀ x ∉ O ∪ A, x ∈ N →
        cutWords hA (y, (u, v)) x = cutWords hA (y', (u', v)) x := fun v x hx hN => by
      rw [cutWords_apply_rest hA (mem_sdiff.mpr ⟨hN, fun h => hx (mem_union_right _ h)⟩),
        cutWords_apply_rest hA (mem_sdiff.mpr ⟨hN, fun h => hx (mem_union_right _ h)⟩)]
    have hon : ∀ (y : (Nᶜ : Finset V) → Fin q) (u : A → Fin q) (v v' : (N \ A : Finset V) → Fin q),
        AgreeOn (O ∪ A) (cutWords hA (y, (u, v))) (cutWords hA (y, (u, v'))) := by
      intro y u v v' x hx
      rcases mem_union.mp hx with h | h
      · have hN : x ∉ N := disjoint_left.mp hO h
        rw [cutWords_apply_notMem hA hN, cutWords_apply_notMem hA hN]
      · rw [cutWords_apply_band hA h, cutWords_apply_band hA h]
    by_cases hy : AgreeOff (O ∪ A) (cutWords hA (y, (u, v))) (cutWords hA (y', (u', v)))
    · refine hT.same _ _ _ _ hy (fun x hx => ?_) (hon _ _ _ _) (hon _ _ _ _)
      change cutWords hA (y, (u, fun x => a x)) x = cutWords hA (y', (u', fun x => a x)) x
      by_cases hN : x ∈ N
      · exact hoff _ x hx hN
      · have := hy x hx
        rw [cutWords_apply_notMem hA hN, cutWords_apply_notMem hA hN] at this ⊢
        exact this
    · rw [hT.zero _ _ hy, bandPart, submatrix_apply, hT.zero]
      intro hy'
      refine hy fun x hx => ?_
      by_cases hN : x ∈ N
      · exact hoff _ x hx hN
      · have := hy' x hx
        rw [cutWords_apply_notMem hA hN, cutWords_apply_notMem hA hN] at this ⊢
        exact this
  · refine hT.zero _ _ fun h' => h (funext fun x => ?_)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp x.2
    have hx : (x : V) ∉ O ∪ A := fun h3 => (mem_union.mp h3).elim
      (fun h4 => disjoint_left.mp hO h4 h1) h2
    have := h' x hx
    rwa [cutWords_apply_rest hA x.2, cutWords_apply_rest hA x.2] at this

/-- A density on `N`, in the same coordinates. -/
theorem submatrix_cutWords_embed (hA : A ⊆ N) (M : Matrix (N → Fin q) (N → Fin q) ℂ) :
    (embed N M).submatrix (cutWords hA) (cutWords hA) =
      (1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ
        M.submatrix (joinWords hA) (joinWords hA) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  rw [submatrix_apply, cutWords_apply, cutWords_apply, embed_split, kroneckerMap_apply, one_apply,
    ite_mul, one_mul, zero_mul, submatrix_apply]

/-- The partial trace over `N`, in the same coordinates. -/
theorem matPtrace2_submatrix_cutWords (hA : A ⊆ N) (Y : Op V q) (b : N → Fin q) :
    matPtrace2 (Y.submatrix (cutWords hA) (cutWords hA)) =
      (Transport.ptrace N Y).submatrix (fun y => split N (b, y)) fun y => split N (b, y) := by
  ext y y'
  have h1 : (q : ℂ) ^ #N ≠ 0 := pow_card_ne_zero N (split N (b, y))
  rw [submatrix_apply, Transport.ptrace_apply, Matrix.smul_apply, expect_apply,
    if_pos (agreeOn_split.mpr rfl), smul_eq_mul, mul_inv_cancel_left₀ h1, matPtrace2]
  simp only [updateFinset_split, submatrix_apply, cutWords_apply]
  exact (joinWords hA).sum_comp fun w => Y (split N (w, y)) (split N (w, y'))

/-- The register `G` is discarded and `N` gets a fresh density. -/
theorem ptrace_mul_embed (hA : A ⊆ N) (hG : G ⊆ N) {X : Op V q} (hX : SupportedOn (N \ G)ᶜ X)
    (M : Matrix (N → Fin q) (N → Fin q) ℂ) :
    (Transport.ptrace G X * embed N M).submatrix (cutWords hA) (cutWords hA) =
      matPtrace2 (X.submatrix (fillWord N G a) (fillWord N G a)) ⊗ₖ
        M.submatrix (joinWords hA) (joinWords hA) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  set i := cutWords hA (y, z) with hi
  set i' := cutWords hA (y', z') with hi'
  have hiN : N.restrict i = joinWords hA z := restrict_split
  have hiN' : N.restrict i' = joinWords hA z' := restrict_split
  have hiC : Nᶜ.restrict i = y := restrict_compl_split
  have hiC' : Nᶜ.restrict i' = y' := restrict_compl_split
  -- the partial trace over `G` is an operator off `N`
  have hsupp : SupportedOn Nᶜ (Transport.ptrace G X) := by
    have h1 := (hX.expect G).smul ((q : ℂ) ^ #G)
    refine h1.mono fun x hx => ?_
    obtain ⟨h2, h3⟩ := mem_sdiff.mp hx
    exact mem_compl.mpr fun h4 => mem_compl.mp h2 (mem_sdiff.mpr ⟨h4, h3⟩)
  rw [submatrix_apply, ← hi, ← hi', mul_embed_apply, sum_eq_single (N.restrict i), hiN', hiN,
    kroneckerMap_apply, submatrix_apply, matPtrace2]
  · congr 1
    have h1 : (q : ℂ) ^ #G ≠ 0 := pow_card_ne_zero G i
    rw [Transport.ptrace_apply, Matrix.smul_apply, expect_apply, if_pos, smul_eq_mul,
      mul_inv_cancel_left₀ h1]
    · refine sum_congr rfl fun u _ => ?_
      rw [submatrix_apply]
      refine hX.same _ _ _ _ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h2, h3⟩ := mem_sdiff.mp (not_not.mp fun h => hx (mem_compl.mpr h))
        have h4 := congrFun hiN ⟨x, h2⟩
        simp only [Function.updateFinset, h3, h2, dif_neg, not_false_iff, dif_pos]
        exact h4
      · intro x hx
        obtain ⟨h2, h3⟩ := mem_sdiff.mp (not_not.mp fun h => hx (mem_compl.mpr h))
        have h4 := ((eq_fillWord_iff (a := a) hG _ y u).mp rfl).2.2
        have h5 := ((eq_fillWord_iff (a := a) hG _ y' u).mp rfl).2.2
        exact (h4 x (mem_sdiff.mpr ⟨h2, h3⟩)).trans (h5 x (mem_sdiff.mpr ⟨h2, h3⟩)).symm
      · intro x hx
        obtain ⟨h2, h3, -⟩ := (eq_fillWord_iff (a := a) hG _ y u).mp rfl
        by_cases hxG : x ∈ G
        · have h4 := congrFun h3 ⟨x, hxG⟩
          simp only [Function.updateFinset, hxG, dif_pos]
          exact h4.symm
        · have hxN : x ∉ N := fun h => mem_compl.mp hx (mem_sdiff.mpr ⟨h, hxG⟩)
          have h4 := congrFun h2 ⟨x, mem_compl.mpr hxN⟩
          have h5 := congrFun hiC ⟨x, mem_compl.mpr hxN⟩
          simp only [Function.updateFinset, hxG, dif_neg, not_false_iff]
          exact h5.trans h4.symm
      · intro x hx
        obtain ⟨h2, h3, -⟩ := (eq_fillWord_iff (a := a) hG _ y' u).mp rfl
        by_cases hxG : x ∈ G
        · have h4 := congrFun h3 ⟨x, hxG⟩
          simp only [Function.updateFinset, hxG, dif_pos]
          exact h4.symm
        · have hxN : x ∉ N := fun h => mem_compl.mp hx (mem_sdiff.mpr ⟨h, hxG⟩)
          have h4 := congrFun h2 ⟨x, mem_compl.mpr hxN⟩
          have h5 := congrFun hiC' ⟨x, mem_compl.mpr hxN⟩
          simp only [Function.updateFinset, hxG, hxN, dif_neg, not_false_iff]
          exact h5.trans h4.symm
    · intro x hx
      have h4 := congrFun hiN ⟨x, hG hx⟩
      simp only [Function.updateFinset, hG hx, dif_pos]
      exact h4
  · intro w _ hw
    rw [hsupp.zero, zero_mul]
    intro h
    refine hw (funext fun x => ?_)
    have := h x (fun h => mem_compl.mp h x.2)
    simpa [Function.updateFinset] using this.symm
  · intro h; exact absurd (mem_univ _) h

end Words

end Insertion

section Patch
open Insertion Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {N A G O R : Finset V}

namespace Insertion

theorem submatrix_gram {α β γ : Type*} [Fintype α] [Fintype β] (S : Matrix α γ ℂ) (e : β ≃ α) :
    (S.submatrix e id)ᴴ * S.submatrix e id = Sᴴ * S := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

omit [NeZero q] in
theorem fill_apply (N G : Finset V) (a j : Word V q) (z : ((Nᶜ : Finset V) → Fin q) × (G → Fin q)) :
    fill N G a j z = if j = fillWord N G a z then 1 else 0 := by
  rw [fill, submatrix_apply, id, one_apply]

omit [NeZero q] in
/-- A column on `N` with blank sites `N \ G` is an operator on `N`. -/
theorem kronecker_mul_fill (hA : A ⊆ N) (a : Word V q)
    (w : Matrix ((A → Fin q) × ((N \ A : Finset V) → Fin q)) (G → Fin q) ℂ) :
    ((1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ w).submatrix
        (cutWords hA).symm id * (fill N G a)ᴴ =
      embed N (w.submatrix (joinWords hA).symm id *
        ((1 : Matrix (N → Fin q) (N → Fin q) ℂ).submatrix id fun u : G → Fin q =>
          N.restrict (Function.updateFinset a G u))ᴴ) := by
  ext i j
  have key : ∀ u : G → Fin q, j = fillWord N G a (Nᶜ.restrict i, u) ↔
      N.restrict j = N.restrict (Function.updateFinset a G u) ∧ AgreeOff N i j := by
    intro u
    rw [fillWord, ← Equiv.symm_apply_eq, ← agreeOn_compl, agreeOn_iff_restrict,
      eq_comm (a := Nᶜ.restrict i)]
    exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single (Nᶜ.restrict i), embed_apply]
  · split_ifs with h
    · rw [Matrix.mul_apply]
      refine sum_congr rfl fun u _ => ?_
      rw [submatrix_apply, cutWords_symm_apply]
      change (1 : Matrix _ _ ℂ) (Nᶜ.restrict i) (Nᶜ.restrict i) *
        w ((joinWords hA).symm (N.restrict i)) u * _ = w ((joinWords hA).symm (N.restrict i)) u * _
      rw [one_apply_eq, one_mul, conjTranspose_apply, conjTranspose_apply, fill_apply,
        submatrix_apply, one_apply]
      congr 2
      exact if_congr ((key u).trans (and_iff_left h)) rfl rfl
    · refine sum_eq_zero fun u _ => ?_
      rw [conjTranspose_apply, fill_apply, if_neg fun h' => h ((key u).mp h').2, star_zero, mul_zero]
  · intro y _ hy
    refine sum_eq_zero fun u _ => ?_
    rw [submatrix_apply, cutWords_symm_apply, kroneckerMap_apply, id, one_apply_ne hy.symm, zero_mul,
      zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- The trace of a normalized density on `N`. -/
theorem trace_restrict_eq_one {m : Op V q} (htr : Transport.ptrace N m = 1) :
    (restrict N m).trace = 1 := by
  have h1 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2 := congrArg trace htr
  rw [Transport.ptrace_apply, trace_smul, trace_expect, trace_one, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] at h2
  rw [trace_restrict]
  have h3 : (q : ℂ) ^ Fintype.card V = (q : ℂ) ^ #N * (q : ℂ) ^ #Nᶜ := by
    rw [← pow_add, card_add_card_compl]
  rw [h3] at h2
  rw [mul_left_cancel₀ (pow_ne_zero _ h1) h2, inv_mul_cancel₀ (pow_ne_zero _ h1)]

/-- The core of the insertion on spins: exact average, supports, blank sites and Gram matrices. -/
theorem exists_columns_on_patch (hA : A ⊆ N) (hG : G ⊆ N) (hO : Disjoint O N) {m : Op V q}
    (hm : m.PosSemidef) (hmN : SupportedOn N m) (htr : Transport.ptrace N m = 1) {H : ℝ}
    (hH : ‖m‖ ≤ Real.exp (-H)) {T : Op V q} (hT : SupportedOn (O ∪ A) T) {ε : ℝ}
    (hε : ‖Transport.ptrace N (m * (Tᴴ * T)) - 1‖ ≤ ε) (a : Word V q) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (M : Fin n → Op V q), (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ e, SupportedOn (O ∪ N) (M e)) ∧ (∀ e, M e * blank (N \ G) a = M e) ∧
      (∀ e, ‖(M e)ᴴ * M e - blank (N \ G) a‖ ≤ ε + 32 * ‖T‖ ^ 2 *
        (((q : ℝ) ^ #G) ^ (3 / 2 : ℝ) * (q : ℝ) ^ #A) * Real.exp (-H / 2)) ∧
      ∀ X : Op V q, SupportedOn (N \ G)ᶜ X →
        T * (Transport.ptrace G X * m) * Tᴴ = ∑ e, (p e : ℂ) • (M e * X * (M e)ᴴ) := by
  -- the density and `T` in the coordinates `Nᶜ`, `A`, `N \ A`
  set E := cutWords (q := q) hA with hE
  set m₀ := restrict N m with hm₀
  have hm₀e : embed N m₀ = m := embed_restrict hmN
  set m' := m₀.submatrix (joinWords hA) (joinWords hA) with hm'
  have h1 : m'.PosSemidef := (restrict_posSemidef N hm).submatrix _
  have h2 : m'.trace = 1 := by
    rw [← trace_restrict_eq_one htr]
    exact (joinWords hA).sum_comp fun z => m₀ z z
  have h3 : ‖m'‖ ≤ Real.exp (-H) :=
    ((norm_submatrix_le _ (joinWords hA).injective (joinWords hA).injective).trans
      (norm_restrict_le N m)).trans hH
  set T' := bandPart hA a T with hT'
  have hTE : T.submatrix E E = onBand ((N \ A : Finset V) → Fin q) T' := submatrix_cutWords hA hO a hT
  have hmE : m.submatrix E E = (1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ m' := by
    rw [← hm₀e]; exact submatrix_cutWords_embed hA m₀
  have hmul : ∀ X Y : Op V q, (X * Y).submatrix E E = X.submatrix E E * Y.submatrix E E := fun X Y =>
    (submatrix_mul_equiv X Y E E E).symm
  have h4 : ‖matPtrace2 (((1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ m') *
      ((onBand ((N \ A : Finset V) → Fin q) T')ᴴ * onBand ((N \ A : Finset V) → Fin q) T')) - 1‖ ≤ ε := by
    have e1 : ((1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ m') *
        ((onBand ((N \ A : Finset V) → Fin q) T')ᴴ * onBand ((N \ A : Finset V) → Fin q) T') =
        (m * (Tᴴ * T)).submatrix E E := by
      rw [hmul, hmul, hmE, hTE, ← conjTranspose_submatrix, hTE]
    have hinj : Function.Injective fun y : (Nᶜ : Finset V) → Fin q => split N (N.restrict a, y) :=
      fun y y' h => (Prod.mk.inj ((split N).injective h)).2
    have e2 : matPtrace2 ((m * (Tᴴ * T)).submatrix E E) - 1 =
        (Transport.ptrace N (m * (Tᴴ * T)) - 1).submatrix (fun y => split N (N.restrict a, y))
          fun y => split N (N.restrict a, y) := by
      rw [matPtrace2_submatrix_cutWords hA _ (N.restrict a)]
      ext y y'
      simp only [Matrix.sub_apply, submatrix_apply, one_apply, hinj.eq_iff]
    rw [e1, e2]
    exact (norm_submatrix_le _ hinj hinj).trans hε
  haveI : Nonempty (G → Fin q) := ⟨G.restrict a⟩
  obtain ⟨n, p, w, hp0, hp1, -, -, hid, hb⟩ := exists_fresh (G → Fin q) h1 h2 h3
  -- the columns, as operators on `V`
  let S : Fin n → Matrix (((Nᶜ : Finset V) → Fin q) × ((A → Fin q) × ((N \ A : Finset V) → Fin q)))
      (((Nᶜ : Finset V) → Fin q) × (G → Fin q)) ℂ := fun e =>
    onBand ((N \ A : Finset V) → Fin q) T' *
      ((1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ w e)
  let M : Fin n → Op V q := fun e => (S e).submatrix E.symm id * (fill N G a)ᴴ
  have hKK : fill N G a * (fill N G a)ᴴ = blank (N \ G) a := fill_mul_conjTranspose hG
  have hK : (fill N G a)ᴴ * fill N G a = 1 := fill_gram hG
  have hKn : ‖fill N G a‖ ≤ 1 := norm_one_submatrix_le (fillWord_injective hG)
  refine ⟨n, p, M, hp0, hp1, fun e => ?_, fun e => ?_, fun e => ?_, fun X hX => ?_⟩
  · -- the support
    have h5 : M e = T * embed N ((w e).submatrix (joinWords hA).symm id *
        ((1 : Matrix (N → Fin q) (N → Fin q) ℂ).submatrix id fun u : G → Fin q =>
          N.restrict (Function.updateFinset a G u))ᴴ) := by
      have h6 : (S e).submatrix E.symm id = T *
          ((1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ w e).submatrix
            E.symm id := by
        have h7 : T = (T.submatrix E E).submatrix E.symm E.symm := by simp
        conv_rhs => rw [h7, hTE]
        rw [submatrix_mul_equiv]
      simp only [M]
      rw [h6, Matrix.mul_assoc, kronecker_mul_fill]
    rw [h5]
    exact (hT.mono (union_subset_union_right hA)).mul
      ((supportedOn_embed N _).mono subset_union_right)
  · -- blank sites
    simp only [M]
    rw [Matrix.mul_assoc, ← hKK, ← Matrix.mul_assoc _ (fill N G a), hK, Matrix.one_mul]
  · -- the Gram matrix
    have h5 : (M e)ᴴ * M e - blank (N \ G) a = fill N G a * ((S e)ᴴ * S e - 1) * (fill N G a)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hKK, ← submatrix_gram (S e) E.symm]
      simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h5]
    have h6 : ‖(S e)ᴴ * S e - 1‖ ≤ ε + 32 * ‖T‖ ^ 2 *
        (((q : ℝ) ^ #G) ^ (3 / 2 : ℝ) * (q : ℝ) ^ #A) * Real.exp (-H / 2) := by
      refine (hb T' h4 e).trans ?_
      have h7 : ((Fintype.card (G → Fin q) : ℕ) : ℝ) = (q : ℝ) ^ #G := by simp
      have h8 : ((Fintype.card (A → Fin q) : ℕ) : ℝ) = (q : ℝ) ^ #A := by simp
      rw [h7, h8]
      have h9 := pow_le_pow_left₀ (norm_nonneg _) (norm_bandPart_le hA a T) 2
      gcongr
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    refine (mul_le_of_le_one_right (norm_nonneg _) hKn).trans ((l2_opNorm_mul _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) hKn).trans h6
  · -- the exact average
    have h5 : ∀ e, M e * X * (M e)ᴴ = (S e * X.submatrix (fillWord N G a) (fillWord N G a) *
        (S e)ᴴ).submatrix E.symm E.symm := by
      intro e
      rw [← fill_conj]
      have h6 : ∀ Y : Matrix (((Nᶜ : Finset V) → Fin q) × (G → Fin q))
          (((Nᶜ : Finset V) → Fin q) × (G → Fin q)) ℂ, (S e * Y * (S e)ᴴ).submatrix E.symm E.symm =
          (S e).submatrix E.symm id * Y * ((S e).submatrix E.symm id)ᴴ := by
        intro Y
        ext i j
        simp [Matrix.mul_apply]
      rw [h6]
      simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h6 := hid T' (X.submatrix (fillWord N G a) (fillWord N G a))
    have h7 : ∑ e, (p e : ℂ) • (M e * X * (M e)ᴴ) = (∑ e, (p e : ℂ) •
        (S e * X.submatrix (fillWord N G a) (fillWord N G a) * (S e)ᴴ)).submatrix E.symm E.symm := by
      ext i j
      simp only [h5, Matrix.sum_apply, Matrix.smul_apply, submatrix_apply]
    rw [h7]
    have h8 : T * (Transport.ptrace G X * m) * Tᴴ = ((T * (Transport.ptrace G X * m) * Tᴴ).submatrix
        E E).submatrix E.symm E.symm := by simp
    rw [h8]
    congr 1
    rw [hmul, hmul, ← conjTranspose_submatrix, hTE, ← hm₀e, ptrace_mul_embed hA hG hX]
    exact h6.symm

theorem pow_ne_zero' (k : ℕ) : (q : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))

omit [NeZero q] in
/-- Partial traces over disjoint regions combine. -/
theorem ptrace_ptrace (h : Disjoint G R) (X : Op V q) : ptrace G (ptrace R X) = ptrace (G ∪ R) X := by
  rw [Transport.ptrace_apply, Transport.ptrace_apply, Transport.ptrace_apply, map_smul, expect_expect,
    smul_smul, card_union_of_disjoint h, pow_add]

/-- Tracing out maximally mixed spins. -/
theorem ptrace_mixed (h : Disjoint G R) {X : Op V q} (hX : SupportedOn Rᶜ X) :
    ptrace (G ∪ R) (((q : ℂ) ^ #R)⁻¹ • X) = ptrace G X := by
  rw [← ptrace_ptrace h, Transport.ptrace_apply R, map_smul, expect_eq_self (hX.smul _), map_smul,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero' _), one_smul]

end Insertion

/-- The data of one insertion on the original spins, with the hypotheses of Section 11.4. The region `N`
receives the density `m`. Then `T` acts on sites `O` outside `N` and on the band `A` in `N`. The sites `G`
in `N` are temporary and hold spins to be discarded. Of the free sites `N \ G` those in `R` are maximally
mixed at the input, and the others are blank. -/
structure InsertionPatch (N A G O R : Finset V) (m T : Op V q) (H ε η : ℝ) : Prop where
  band : A ⊆ N
  temporary : G ⊆ N
  mixed : R ⊆ N \ G
  outside : Disjoint O N
  /-- `m` is a density on `N`. -/
  pos : m.PosSemidef
  supp_m : SupportedOn N m
  trace_m : ptrace N m = 1
  /-- Eq. (239). -/
  norm_m : ‖m‖ ≤ Real.exp (-H)
  supp_T : SupportedOn (O ∪ A) T
  /-- The second bound of Eq. (223): `T` is close to an isometry on the average over `m`. -/
  gram : ‖ptrace N (m * (Tᴴ * T)) - 1‖ ≤ ε
  /-- Eq. (241), with the dimension of the temporary and the mixed spins. -/
  small : ε + 32 * ‖T‖ ^ 2 * (((q : ℝ) ^ (#G + #R)) ^ (3 / 2 : ℝ) * (q : ℝ) ^ #A) *
    Real.exp (-H / 2) ≤ η
  half : η ≤ 1 / 2

/-- **Section 11.4, insertion of a fresh inside on the original spins.** Let the input `X` occupy the sites
outside `N` and the temporary sites `G`. The exact operation `X ↦ T (Tr_G X ⊗ m) T†` is a finite average
of operations with a unitary gate `w` and then a weak gate `b` on `O ∪ N`. Their input is `X`, next to
maximally mixed spins on `R` and the letters of `a` on the other free sites of `N`. With `R = ∅` all free
sites are blank, and with `R = {x₀}` one spin is mixed. -/
theorem exists_insertion_gates {m T : Op V q} {H ε η : ℝ} (h : InsertionPatch N A G O R m T H ε η)
    (a : Word V q) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (b w : Fin n → Gate V q), (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ e, (b e).supp = O ∪ N ∧ (w e).supp = O ∪ N ∧ (w e).IsUnitary ∧ (b e).size ≤ 6 * η) ∧
      ∀ X : Op V q, SupportedOn (N \ G)ᶜ X → T * (ptrace G X * m) * Tᴴ =
        ∑ e, (p e : ℂ) • ((b e).op * (w e).op *
          (((q : ℂ) ^ #R)⁻¹ • X * blank ((N \ G) \ R) a) * ((b e).op * (w e).op)ᴴ) := by
  obtain ⟨hA, hG, hR, hO, hm, hmN, htr, hH, hT, hε, hη, hη2⟩ := h
  have hGR : Disjoint G R := (disjoint_sdiff.mono_right hR)
  have hG' : G ∪ R ⊆ N := union_subset hG (hR.trans sdiff_subset)
  obtain ⟨n, p, M, hp0, hp1, hMs, hMb, hMg, hM⟩ :=
    exists_columns_on_patch hA hG' hO hm hmN htr hH hT hε a
  rw [card_union_of_disjoint hGR] at hMg
  have hD : N \ (G ∪ R) ⊆ O ∪ N := sdiff_subset.trans subset_union_right
  choose b w hb hw hwu hbs hMe using fun e =>
    exists_gates_of_blank hD (hMs e) (hMb e) ((hMg e).trans hη) hη2
  refine ⟨n, p, b, w, hp0, hp1, fun e => ⟨hb e, hw e, hwu e, hbs e⟩, fun X hX => ?_⟩
  have h1 : SupportedOn (N \ (G ∪ R))ᶜ (((q : ℂ) ^ #R)⁻¹ • X) :=
    (hX.mono (compl_subset_compl.mpr (sdiff_subset_sdiff Subset.rfl subset_union_left))).smul _
  have h2 := hM _ h1
  rw [ptrace_mixed hGR (hX.mono (compl_subset_compl.mpr hR))] at h2
  rw [h2]
  refine sum_congr rfl fun e _ => ?_
  have h3 : (N \ G) \ R = N \ (G ∪ R) := by ext x; simp [and_assoc, not_or]
  rw [conj_eq_of_blank h1 (hMe e), h3]

end Patch

section Rows
open Insertion Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

namespace Insertion

/-- The operation `X ↦ T (Tr_G X ⊗ m) T†` on the operators `X` off `D` is the finite average of the
operations `X ↦ (b w) (c X |a⟩⟨a|_B) (b w)†`. -/
def Implements {ι : Type*} [Fintype ι] (p : ι → ℝ) (b w : ι → Op V q) (c : ℂ) (a : Word V q)
    (D B G : Finset V) (T m : Op V q) : Prop :=
  ∀ X : Op V q, SupportedOn Dᶜ X → T * (ptrace G X * m) * Tᴴ =
    ∑ e, (p e : ℂ) • (b e * w e * (c • X * blank B a) * (b e * w e)ᴴ)

omit [NeZero q] in
/-- Operations on disjoint patches combine. -/
theorem Implements.mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {p₁ : ι₁ → ℝ} {p₂ : ι₂ → ℝ}
    {b₁ w₁ : ι₁ → Op V q} {b₂ w₂ : ι₂ → Op V q} {c₁ c₂ : ℂ} {a : Word V q}
    {P₁ P₂ D₁ D₂ B₁ B₂ G₁ G₂ : Finset V} {T₁ T₂ m₁ m₂ : Op V q}
    (h₁ : Implements p₁ b₁ w₁ c₁ a D₁ B₁ G₁ T₁ m₁) (h₂ : Implements p₂ b₂ w₂ c₂ a D₂ B₂ G₂ T₂ m₂)
    (hP : Disjoint P₁ P₂) (hD₁ : D₁ ⊆ P₁) (hB₁ : B₁ ⊆ P₁) (hG₁ : G₁ ⊆ P₁) (hG₂ : G₂ ⊆ P₂)
    (hm₁ : SupportedOn P₁ m₁) (hT₂ : SupportedOn P₂ T₂) (hm₂ : SupportedOn P₂ m₂)
    (hw₁ : ∀ e, SupportedOn P₁ (w₁ e)) (hb₂ : ∀ e, SupportedOn P₂ (b₂ e))
    (hw₂ : ∀ e, SupportedOn P₂ (w₂ e)) :
    Implements (fun e : ι₁ × ι₂ => p₁ e.1 * p₂ e.2) (fun e => b₁ e.1 * b₂ e.2)
      (fun e => w₁ e.1 * w₂ e.2) (c₁ * c₂) a (D₁ ∪ D₂) (B₁ ∪ B₂) (G₁ ∪ G₂) (T₁ * T₂) (m₁ * m₂) := by
  intro X hX
  have hoff : ∀ {Z : Finset V} {A : Op V q}, Z ⊆ P₁ → SupportedOn P₂ A → SupportedOn Zᶜ A :=
    fun hZ hA => hA.compl_of_disjoint (hP.symm.mono_right hZ)
  have hX₂ : SupportedOn D₂ᶜ X := hX.mono (compl_subset_compl.mpr subset_union_right)
  -- the operation on the second patch leaves the sites `D₁` alone
  set X₁ := T₂ * (ptrace G₂ X * m₂) * T₂ᴴ with hX₁
  have hX₁s : SupportedOn D₁ᶜ X₁ := by
    have h3 : SupportedOn D₁ᶜ (ptrace G₂ X) := by
      rw [Transport.ptrace_apply]
      exact ((hX.expect G₂).mono (sdiff_subset.trans
        (compl_subset_compl.mpr subset_union_left))).smul _
    exact ((hoff hD₁ hT₂).mul (h3.mul (hoff hD₁ hm₂))).mul (hoff hD₁ hT₂).conjTranspose
  have hl : T₁ * T₂ * (ptrace (G₁ ∪ G₂) X * (m₁ * m₂)) * (T₁ * T₂)ᴴ =
      T₁ * (ptrace G₁ X₁ * m₁) * T₁ᴴ := by
    have h3 : ptrace G₁ X₁ = T₂ * (ptrace (G₁ ∪ G₂) X * m₂) * T₂ᴴ := by
      rw [hX₁, Transport.ptrace_apply, expect_mul_mul (hoff hG₁ hT₂) (hoff hG₁ hT₂).conjTranspose,
        expect_mul_right _ (hoff hG₁ hm₂), ← ptrace_ptrace (hP.mono hG₁ hG₂), Transport.ptrace_apply G₁]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h3, conjTranspose_mul]
    have c1 := hm₁.mul_comm hm₂ hP
    have c2 := hm₁.mul_comm hT₂.conjTranspose hP
    generalize ptrace (G₁ ∪ G₂) X = Y
    calc T₁ * T₂ * (Y * (m₁ * m₂)) * (T₂ᴴ * T₁ᴴ)
        = T₁ * T₂ * Y * m₂ * (m₁ * T₂ᴴ) * T₁ᴴ := by rw [c1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [c2]; simp only [Matrix.mul_assoc]
  rw [hl, h₁ X₁ hX₁s, hX₁, h₂ X hX₂, Fintype.sum_prod_type]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [smul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
  refine sum_congr rfl fun e₂ _ => ?_
  have c1 := ((supportedOn_blank B₁ a).mono hB₁).mul_comm ((hb₂ e₂).mul (hw₂ e₂)).conjTranspose hP
  have c2 := (hw₁ e₁).mul_comm (hb₂ e₂) hP
  have c3 : (b₁ e₁ * b₂ e₂) * (w₁ e₁ * w₂ e₂) = (b₁ e₁ * w₁ e₁) * (b₂ e₂ * w₂ e₂) := by
    calc _ = b₁ e₁ * (b₂ e₂ * w₁ e₁) * w₂ e₂ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c2]; simp only [Matrix.mul_assoc]
  have c4 := blank_mul_blank B₂ B₁ a
  rw [union_comm] at c4
  dsimp only
  rw [c3, ← c4, conjTranspose_mul (b₁ e₁ * w₁ e₁)]
  generalize b₁ e₁ * w₁ e₁ = K₁ at *
  generalize b₂ e₂ * w₂ e₂ = K₂ at *
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  · push_cast; ring
  · calc K₁ * (K₂ * (X * blank B₂ a) * K₂ᴴ * blank B₁ a) * K₁ᴴ
        = K₁ * (K₂ * (X * blank B₂ a) * (K₂ᴴ * blank B₁ a)) * K₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← c1]; simp only [Matrix.mul_assoc]

omit [NeZero q] in
theorem implements_one (a : Word V q) : Implements (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => 1) 1 a
    ∅ ∅ ∅ (1 : Op V q) 1 := by
  intro X _
  simp [blank_empty, Transport.ptrace_apply, expect_eq_self (Z := ∅) (A := X)
    (by rw [compl_empty]; exact SupportedOn.univ X)]

end Insertion

/-- **Section 11.4, one row of the table.** The insertions of `exists_insertion_gates` on a list `L` of
patches `O i ∪ N i` with disjoint supports are carried out in parallel, by one layer of unitary gates
`w e i` followed by one layer of weak gates `b e i`. The input `X` occupies all sites but the free sites
`N i \ G i`. Of these the sites in `R i` are maximally mixed, and the others hold the letters of `a`. -/
theorem exists_insertion_row {I : Type*} (L : List I) (hL : L.Nodup) {N A G O R : I → Finset V}
    {m T : I → Op V q} {H ε : I → ℝ} {η : ℝ}
    (hI : ∀ i ∈ L, InsertionPatch (N i) (A i) (G i) (O i) (R i) (m i) (T i) (H i) (ε i) η)
    (hd : L.Pairwise fun i j => Disjoint (O i ∪ N i) (O j ∪ N j)) (a : Word V q) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (b w : Fin n → I → Gate V q), (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      (∀ e, ∀ i ∈ L, (b e i).supp = O i ∪ N i ∧ (w e i).supp = O i ∪ N i ∧ (w e i).IsUnitary ∧
        (b e i).size ≤ 6 * η) ∧
      (∀ e, DisjointLayer (L.map (b e)) ∧ DisjointLayer (L.map (w e))) ∧
      ∀ X : Op V q, SupportedOn (suppUnion (fun i => N i \ G i) L)ᶜ X →
        (L.map T).prod * (ptrace (suppUnion G L) X * (L.map m).prod) * ((L.map T).prod)ᴴ =
          ∑ e, (p e : ℂ) • (gprod (L.map (b e)) * gprod (L.map (w e)) *
            (((q : ℂ) ^ #(suppUnion R L))⁻¹ • X *
              blank (suppUnion (fun i => (N i \ G i) \ R i) L) a) *
            (gprod (L.map (b e)) * gprod (L.map (w e)))ᴴ) := by
  classical
  suffices h : ∃ (n : ℕ) (p : Fin n → ℝ) (b w : Fin n → I → Gate V q), (∀ e, 0 ≤ p e) ∧
      ∑ e, p e = 1 ∧ (∀ e, ∀ i ∈ L, (b e i).supp = O i ∪ N i ∧ (w e i).supp = O i ∪ N i ∧
        (w e i).IsUnitary ∧ (b e i).size ≤ 6 * η) ∧
      Implements p (fun e => gprod (L.map (b e))) (fun e => gprod (L.map (w e)))
        (((q : ℂ) ^ #(suppUnion R L))⁻¹) a (suppUnion (fun i => N i \ G i) L)
        (suppUnion (fun i => (N i \ G i) \ R i) L) (suppUnion G L) (L.map T).prod (L.map m).prod by
    obtain ⟨n, p, b, w, hp, hp1, hg, h⟩ := h
    refine ⟨n, p, b, w, hp, hp1, hg, fun e => ⟨?_, ?_⟩, h⟩
    · rw [disjointLayer_map_iff]
      exact hd.imp_of_mem fun {i j} hi hj h => by rwa [(hg e i hi).1, (hg e j hj).1]
    · rw [disjointLayer_map_iff]
      exact hd.imp_of_mem fun {i j} hi hj h => by rwa [(hg e i hi).2.1, (hg e j hj).2.1]
  induction L with
  | nil =>
    refine ⟨1, fun _ => 1, fun _ i => Gate.idle ∅, fun _ i => Gate.idle ∅, fun _ => zero_le_one,
      by simp, fun _ i hi => absurd hi (List.not_mem_nil), ?_⟩
    simpa using implements_one a
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
    have hmem : ∀ {k}, k ∈ L → k ∈ i :: L := fun hk => List.mem_cons_of_mem _ hk
    have hi0 : i ∈ i :: L := List.mem_cons_self ..
    obtain ⟨n₂, p₂, b₂, w₂, hp₂, hp₂', hg₂, h₂⟩ := ih hL (fun k hk => hI k (hmem hk)) hd2
    obtain ⟨n₁, p₁, b₁, w₁, hp₁, hp₁', hg₁, h₁⟩ := exists_insertion_gates (hI i hi0) a
    have h₁' : Implements p₁ (fun e => (b₁ e).op) (fun e => (w₁ e).op) (((q : ℂ) ^ #(R i))⁻¹) a
      (N i \ G i) ((N i \ G i) \ R i) (G i) (T i) (m i) := h₁
    -- supports
    set P₂ := suppUnion (fun k => O k ∪ N k) L with hP₂
    have hP : Disjoint (O i ∪ N i) P₂ := disjoint_suppUnion_right.mpr fun k hk => hd1 k hk
    have hsub : ∀ k ∈ L, O k ∪ N k ⊆ P₂ := fun k hk =>
      subset_suppUnion (S := fun k => O k ∪ N k) hk
    have hprod : ∀ {F : I → Op V q}, (∀ k ∈ L, SupportedOn (O k ∪ N k) (F k)) →
        SupportedOn P₂ (L.map F).prod := fun {F} hF => SupportedOn.list_prod fun B hB => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
      exact (hF k hk).mono (hsub k hk)
    have hgprod : ∀ {F : I → Gate V q}, (∀ k ∈ L, (F k).supp = O k ∪ N k) →
        SupportedOn P₂ (gprod (L.map F)) := fun {F} hF => supportedOn_gprod fun g hg => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      rw [hF k hk]; exact hsub k hk
    have hG₂ : suppUnion G L ⊆ P₂ := suppUnion_subset_iff.mpr fun k hk =>
      ((hI k (hmem hk)).temporary.trans subset_union_right).trans (hsub k hk)
    have h := Implements.mul (P₁ := O i ∪ N i) (P₂ := P₂) h₁' h₂ hP
      (sdiff_subset.trans subset_union_right)
      ((sdiff_subset.trans sdiff_subset).trans subset_union_right)
      ((hI i hi0).temporary.trans subset_union_right) hG₂ ((hI i hi0).supp_m.mono subset_union_right)
      (hprod fun k hk => (hI k (hmem hk)).supp_T.mono (union_subset_union_right (hI k (hmem hk)).band))
      (hprod fun k hk => (hI k (hmem hk)).supp_m.mono subset_union_right)
      (fun e => (hg₁ e).2.1 ▸ (w₁ e).supp_op) (fun e => hgprod fun k hk => (hg₂ e k hk).1)
      (fun e => hgprod fun k hk => (hg₂ e k hk).2.1)
    let f : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) := finProdFinEquiv
    let ins : Gate V q → (I → Gate V q) → I → Gate V q := fun g F => Function.update F i g
    have hins : ∀ (g : Gate V q) (F : I → Gate V q), (i :: L).map (ins g F) = g :: L.map F := by
      intro g F
      rw [List.map_cons]
      congr 1
      · exact Function.update_self ..
      · exact List.map_congr_left fun x hx =>
          Function.update_of_ne (fun e : x = i => hi (e ▸ hx)) _ _
    refine ⟨n₁ * n₂, fun e => p₁ (f.symm e).1 * p₂ (f.symm e).2,
      fun e => ins (b₁ (f.symm e).1) (b₂ (f.symm e).2), fun e => ins (w₁ (f.symm e).1) (w₂ (f.symm e).2),
      fun e => mul_nonneg (hp₁ _) (hp₂ _), ?_, fun e k hk => ?_, ?_⟩
    · rw [f.symm.sum_comp fun e : Fin n₁ × Fin n₂ => p₁ e.1 * p₂ e.2, Fintype.sum_prod_type]
      simp only [← mul_sum, hp₂', mul_one, hp₁']
    · rcases eq_or_ne k i with rfl | hki
      · simp only [ins, Function.update_self]
        exact hg₁ _
      · simp only [ins, Function.update_of_ne hki]
        exact hg₂ _ k ((List.mem_cons.mp hk).resolve_left hki)
    · intro X hX
      have h3 := h X (by simpa only [suppUnion_cons] using hX)
      have hRd : Disjoint (R i) (suppUnion R L) := hP.mono
        (((hI i hi0).mixed.trans sdiff_subset).trans subset_union_right)
        (suppUnion_subset_iff.mpr fun k hk =>
          (((hI k (hmem hk)).mixed.trans sdiff_subset).trans subset_union_right).trans (hsub k hk))
      have hc : ((q : ℂ) ^ #(suppUnion R (i :: L)))⁻¹ =
          ((q : ℂ) ^ #(R i))⁻¹ * ((q : ℂ) ^ #(suppUnion R L))⁻¹ := by
        rw [suppUnion_cons, card_union_of_disjoint hRd, pow_add, mul_inv]
      simp only [hins, gprod_cons, List.map_cons, List.prod_cons, suppUnion_cons] at h3 ⊢
      rw [h3, ← f.symm.sum_comp]
      rw [suppUnion_cons] at hc
      rw [hc]

omit [NeZero q] in
/-- Adding blank sites `B` and a scalar to the input of an operation `G` off `B`. -/
theorem Insertion.smul_conj_mul_blank {G Y : Op V q} {B : Finset V} (hG : SupportedOn Bᶜ G) (r : ℂ)
    (a : Word V q) :
    r • (G * Y * Gᴴ) * blank B a = G * (r • Y * blank B a) * Gᴴ := by
  have h := hG.conjTranspose.mul_comm (supportedOn_blank B a) disjoint_compl_left
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h]

omit [NeZero q] in
/-- **Section 11.4, two rows in succession.** The first row, or the sources, prepared the finite sum over
`z`, with operations `K' z` off the sites `B` and an input on the sites `B₀`. The second row has operations
`K e` and uses `B` as its blank sites. The result has the product operations and the joint input. -/
theorem sum_conj_input {E Z : Type*} [Fintype E] [Fintype Z] {p : E → ℝ} {c : Z → ℝ} {K : E → Op V q}
    {K' : Z → Op V q} {B B₀ : Finset V} (hK' : ∀ z, SupportedOn Bᶜ (K' z)) (r r₀ : ℂ) (a : Word V q) :
    ∑ e, (p e : ℂ) • (K e * (r • (∑ z, (c z : ℂ) • (K' z * (r₀ • blank B₀ a) * (K' z)ᴴ)) *
      blank B a) * (K e)ᴴ) = ∑ e, ∑ z, ((p e * c z : ℝ) : ℂ) •
        (K e * K' z * ((r * r₀) • blank (B₀ ∪ B) a) * (K e * K' z)ᴴ) := by
  refine sum_congr rfl fun e _ => ?_
  rw [smul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [smul_comm, Matrix.smul_mul, smul_conj_mul_blank (hK' z), conjTranspose_mul (K e), smul_smul,
    Matrix.smul_mul, blank_mul_blank]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, Complex.ofReal_mul]
  congr 1
  ring

end Rows

/-! ### Sources -/

section Sources
open Insertion
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The projector onto the letters of `a` on `P` comes from the basis state on the patch. -/
theorem Insertion.embed_single (P : Finset V) (a : Word V q) :
    embed P (Matrix.single (P.restrict a) (P.restrict a) 1) = blank P a := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [embed_apply, if_pos (AgreeOff.refl P i), single_apply, blank_apply]
    refine if_congr ?_ rfl rfl
    rw [agreeOn_iff_restrict]
    exact ⟨fun h => ⟨rfl, h.1.symm⟩, fun h => ⟨h.2.symm, h.2.symm⟩⟩
  · rw [blank_apply, if_neg fun h => hij h.1, embed_apply]
    split_ifs with h1
    · rw [single_apply, if_neg]
      rintro ⟨h2, h3⟩
      exact hij (h1.eq_of_agreeOn (agreeOn_iff_restrict.mpr (h2.symm.trans h3)))
    · rfl

/-- **Eqs. (220) and (221).** The amplitude `Lo M G` has the outside factor `Lo` and the inside `M` on
`N`. Tracing `N` out of its density leaves `Lo Q Lo†`, where `Q = Tr_N [M† M G G†]` is the outside
weight. This is how the weight of a replacement is prepared on the temporary sites. -/
theorem ptrace_amplitude {N : Finset V} {Lo M : Op V q} (hLo : SupportedOn Nᶜ Lo)
    (hM : SupportedOn N M) (G : Op V q) :
    Transport.ptrace N (Lo * M * G * (Lo * M * G)ᴴ) =
      Lo * Transport.ptrace N (Mᴴ * M * (G * Gᴴ)) * Loᴴ := by
  have h1 : Lo * M * G * (Lo * M * G)ᴴ = Lo * (M * (G * Gᴴ * Mᴴ)) * Loᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h2 := Transport.expect_mul_comm hM (G * Gᴴ * Mᴴ)
  rw [h1, Transport.ptrace_apply, Transport.ptrace_apply, expect_mul_mul hLo hLo.conjTranspose, h2]
  have h4 : G * Gᴴ * Mᴴ * M = G * Gᴴ * (Mᴴ * M) := by simp only [Matrix.mul_assoc]
  have h5 := Transport.expect_mul_comm (hM.conjTranspose.mul hM) (G * Gᴴ)
  rw [h4, ← h5, Matrix.mul_smul, Matrix.smul_mul]

/-- The input of a branch: the letters of `a` on the sites off `R`, and maximally mixed spins on `R`. -/
theorem productOp_input (a : Word V q) (R : Finset V) :
    productOp (fun x => if x ∈ R then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
      Matrix.single (a x) (a x) 1) = ((q : ℂ) ^ #R)⁻¹ • blank Rᶜ a := by
  ext i j
  rw [productOp_apply, Matrix.smul_apply, blank_apply]
  by_cases h : i = j ∧ AgreeOn Rᶜ i a
  · obtain ⟨rfl, h2⟩ := h
    rw [if_pos ⟨rfl, h2⟩, smul_eq_mul, mul_one, ← inv_pow]
    conv_rhs => rw [← prod_const, ← Fintype.prod_ite_mem]
    refine prod_congr rfl fun x _ => ?_
    split_ifs with hx
    · simp
    · rw [h2 x (mem_compl.mpr hx), Matrix.single_apply_same]
  · rw [if_neg h, smul_zero]
    obtain ⟨x, hx⟩ : ∃ x, i x ≠ j x ∨ (x ∉ R ∧ i x ≠ a x) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun x => (hn x).1, fun x hx => (hn x).2 (mem_compl.mp hx)⟩
    refine prod_eq_zero (mem_univ x) ?_
    split_ifs with hxR
    · rw [Matrix.smul_apply, one_apply_ne (hx.resolve_right fun h => h.1 hxR), smul_zero]
    · rw [Matrix.single_apply, if_neg]
      rintro ⟨h1, h2⟩
      rcases hx with hx | hx
      · exact hx (h1.symm.trans h2)
      · exact hx.2 h1.symm

variable [NeZero q]

/-- **Section 11.4, sources.** A positive operator on a patch `P` is a finite positive combination of
states `W |a⟩⟨a|_P W†` with unitary gates `W` on `P`, for any prescribed word `a`. -/
theorem exists_source {P : Finset V} {Ω : Op V q} (hΩ : Ω.PosSemidef) (hP : SupportedOn P Ω)
    (a : Word V q) : ∃ (n : ℕ) (c : Fin n → ℝ) (W : Fin n → Gate V q), (∀ j, 0 ≤ c j) ∧
      (∀ j, (W j).supp = P ∧ (W j).IsUnitary) ∧
      Ω = ∑ j, (c j : ℂ) • ((W j).op * blank P a * (W j).opᴴ) := by
  have hω := restrict_posSemidef P hΩ
  set ω := restrict P Ω with hωdef
  set a' : P → Fin q := P.restrict a with ha'
  -- a unitary from the basis vector of the word to each eigenvector
  have hU : ∀ j, ∃ U ∈ unitary (Matrix (P → Fin q) (P → Fin q) ℂ),
      U * Matrix.single a' a' 1 * Uᴴ = ket (eigvec hω.1 j) := by
    intro j
    have h1 : (Matrix.replicateCol Unit (Pi.single a' (1 : ℂ)))ᴴ *
        Matrix.replicateCol Unit (Pi.single a' (1 : ℂ)) =
        (Matrix.replicateCol Unit (eigvec hω.1 j))ᴴ * Matrix.replicateCol Unit (eigvec hω.1 j) := by
      ext x y
      have h2 := star_dotProduct_self (eigvec hω.1 j)
      rw [vnorm_eigvec] at h2
      simp only [Matrix.mul_apply, conjTranspose_apply, replicateCol_apply]
      rw [dotProduct] at h2
      simp only [Pi.star_apply] at h2
      rw [h2]
      simp [Pi.single_apply]
    obtain ⟨U, hU, hUe⟩ := exists_unitary_of_gram_eq h1
    refine ⟨U, hU, ?_⟩
    have h3 : U *ᵥ Pi.single a' (1 : ℂ) = eigvec hω.1 j := by
      funext x
      have := congrFun (congrFun hUe x) ()
      simpa only [Matrix.mul_apply, replicateCol_apply, mulVec, dotProduct] using this
    have h4 : Matrix.single a' a' (1 : ℂ) = ket (Pi.single a' (1 : ℂ)) := by
      ext x y
      have hx : a' = x ↔ x = a' := eq_comm
      have hy : a' = y ↔ y = a' := eq_comm
      by_cases hx' : x = a' <;> by_cases hy' : y = a' <;>
        simp [ket, vecMulVec_apply, hx, hy, hx', hy']
    rw [h4, mul_ket_mul, h3]
  choose U hU hUe using hU
  have hsum : ω = ∑ j, (hω.1.eigenvalues j : ℂ) • ket (eigvec hω.1 j) := by
    conv_lhs => rw [← hermFn_eq_spectral hω.1]
    ext x y
    simp only [hermFn, Matrix.sum_apply, Matrix.smul_apply, ket, vecMulVec_apply, Pi.star_apply,
      Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, id,
      smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    change _ * _ * star (eigvec hω.1 j y) = _
    change eigvec hω.1 j x * _ * _ = _
    ring
  let e := Fintype.equivFin (P → Fin q)
  refine ⟨Fintype.card (P → Fin q), fun k => hω.1.eigenvalues (e.symm k),
    fun k => Gate.ofUnitary P (embed P (U (e.symm k))) (supportedOn_embed _ _)
      (embed_mem_unitary_iff.mpr (hU _)), fun k => hω.eigenvalues_nonneg _,
    fun k => ⟨rfl, Gate.isUnitary_ofUnitary ..⟩, ?_⟩
  have h1 : ∀ k, embed P (U k) * blank P a * (embed P (U k))ᴴ = embed P (ket (eigvec hω.1 k)) := by
    intro k
    rw [← embed_single, ← embed_conjTranspose, ← map_mul, ← map_mul, hUe]
  calc Ω = embed P ω := (embed_restrict hP).symm
    _ = ∑ k, (hω.1.eigenvalues k : ℂ) • (embed P (U k) * blank P a * (embed P (U k))ᴴ) := by
        conv_lhs => rw [hsum]
        rw [map_sum]
        exact sum_congr rfl fun k _ => by rw [map_smul, h1]
    _ = _ := (e.symm.sum_comp fun k => (hω.1.eigenvalues k : ℂ) •
        (embed P (U k) * blank P a * (embed P (U k))ᴴ)).symm

/-- **Section 11.4, sources on disjoint patches.** For a list `L` of disjoint patches, the product of
positive operators on the patches is a finite positive combination of the states obtained from one
layer of unitary gates, one on each patch, and the basis state `|a⟩⟨a|` on the union of the patches. -/
theorem exists_sources {I : Type*} {P : I → Finset V} {Ω : I → Op V q} (L : List I) (hL : L.Nodup)
    (hd : L.Pairwise fun i j => Disjoint (P i) (P j)) (hΩ : ∀ i ∈ L, (Ω i).PosSemidef)
    (hP : ∀ i ∈ L, SupportedOn (P i) (Ω i)) (a : Word V q) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (W : Fin n → I → Gate V q), (∀ j, 0 ≤ c j) ∧
      (∀ j i, (W j i).supp = P i ∧ (W j i).IsUnitary) ∧ (∀ j, DisjointLayer (L.map (W j))) ∧
      (L.map Ω).prod = ∑ j, (c j : ℂ) •
        (gprod (L.map (W j)) * blank (suppUnion P L) a * (gprod (L.map (W j)))ᴴ) := by
  classical
  induction L with
  | nil =>
    refine ⟨1, fun _ => 1, fun _ i => Gate.idle (P i), fun _ => zero_le_one,
      fun _ i => ⟨rfl, Gate.isUnitary_idle _⟩, fun _ => disjointLayer_nil, ?_⟩
    simp [blank_empty]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨hd1, hd2⟩ := List.pairwise_cons.mp hd
    obtain ⟨n, c, W, hc, hW, -, hprod⟩ := ih hL hd2 (fun k hk => hΩ k (List.mem_cons_of_mem _ hk))
      fun k hk => hP k (List.mem_cons_of_mem _ hk)
    obtain ⟨n', c', W', hc', hW', hprod'⟩ :=
      exists_source (hΩ i (List.mem_cons_self ..)) (hP i (List.mem_cons_self ..)) a
    let G : Fin n' × Fin n → I → Gate V q := fun k => Function.update (W k.2) i (W' k.1)
    have hG1 : ∀ k, G k i = W' k.1 := fun k => Function.update_self ..
    have hG2 : ∀ k, L.map (G k) = L.map (W k.2) := fun k => List.map_congr_left fun x hx =>
      Function.update_of_ne (fun e : x = i => hi (e ▸ hx)) _ _
    have hGs : ∀ k x, (G k x).supp = P x ∧ (G k x).IsUnitary := by
      intro k x
      rcases eq_or_ne x i with rfl | hx
      · rw [hG1]; exact hW' _
      · rw [show G k x = W k.2 x from Function.update_of_ne hx _ _]; exact hW _ _
    have hsuppW : ∀ k, SupportedOn (suppUnion P L) (gprod (L.map (W k))) := fun k =>
      supportedOn_gprod fun g hg => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        rw [(hW k x).1]
        exact subset_suppUnion hx
    have hdis : Disjoint (P i) (suppUnion P L) := disjoint_suppUnion_right.mpr fun k hk => hd1 k hk
    have hterm : ∀ k : Fin n' × Fin n,
        (W' k.1).op * blank (P i) a * (W' k.1).opᴴ *
          (gprod (L.map (W k.2)) * blank (suppUnion P L) a * (gprod (L.map (W k.2)))ᴴ) =
        gprod ((i :: L).map (G k)) * blank (suppUnion P (i :: L)) a *
          (gprod ((i :: L).map (G k)))ᴴ := by
      intro k
      rw [List.map_cons, gprod_cons, hG1, hG2, suppUnion_cons, ← blank_mul_blank, conjTranspose_mul]
      have hWi : SupportedOn (P i) (W' k.1).op := (hW' k.1).1 ▸ (W' k.1).supp_op
      have c1 := hWi.conjTranspose.mul_comm (hsuppW k.2) hdis
      have c2 := (supportedOn_blank (P i) a).mul_comm (hsuppW k.2) hdis
      have c3 := hWi.conjTranspose.mul_comm (supportedOn_blank (suppUnion P L) a) hdis
      have c4 := hWi.conjTranspose.mul_comm (hsuppW k.2).conjTranspose hdis
      generalize gprod (L.map (W k.2)) = H at *
      generalize blank (suppUnion P L) a = R at *
      generalize blank (P i) a = Q at *
      generalize (W' k.1).op = U at *
      calc U * Q * Uᴴ * (H * R * Hᴴ) = U * Q * (Uᴴ * H) * R * Hᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Q * H) * (Uᴴ * R) * Hᴴ := by rw [c1]; simp only [Matrix.mul_assoc]
        _ = U * H * Q * R * (Uᴴ * Hᴴ) := by rw [c2, c3]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [c4]; simp only [Matrix.mul_assoc]
    let e : Fin n' × Fin n ≃ Fin (n' * n) := finProdFinEquiv
    refine ⟨n' * n, fun k => c' (e.symm k).1 * c (e.symm k).2, fun k => G (e.symm k),
      fun k => mul_nonneg (hc' _) (hc _), fun k => hGs _, fun k => ?_, ?_⟩
    · rw [disjointLayer_map_iff]
      exact hd.imp fun {x y} h => by rwa [(hGs _ x).1, (hGs _ y).1]
    · rw [List.map_cons, List.prod_cons, hprod, hprod', Matrix.sum_mul,
        e.symm.sum_comp fun k => ((c' k.1 * c k.2 : ℝ) : ℂ) • (gprod ((i :: L).map (G k)) *
          blank (suppUnion P (i :: L)) a * (gprod ((i :: L).map (G k)))ᴴ), Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← hterm (j, k), Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

end Sources

/-! ### The coordinates of a cut -/

section CutCoordinates
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

namespace Insertion

/-- The coordinates of a cut around `N`: a word on `V` as a word off `N` and a word on `N`. In these
coordinates the operators on `V` are matrices on `o × ι`, with the outside `o` and the inside `ι`. -/
def cutEquiv (N : Finset V) : ((Nᶜ : Finset V) → Fin q) × (N → Fin q) ≃ Word V q :=
  (Equiv.prodComm _ _).trans (split N)

theorem cutEquiv_apply (N : Finset V) (z : ((Nᶜ : Finset V) → Fin q) × (N → Fin q)) :
    cutEquiv N z = split N (z.2, z.1) := rfl

/-- An operator on `N` in the coordinates of the cut. -/
theorem submatrix_cutEquiv_embed (N : Finset V) (M : Matrix (N → Fin q) (N → Fin q) ℂ) :
    (embed N M).submatrix (cutEquiv N) (cutEquiv N) =
      (1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ M := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  rw [submatrix_apply, cutEquiv_apply, cutEquiv_apply, embed_split, kroneckerMap_apply, one_apply,
    ite_mul, one_mul, zero_mul]

/-- An operator off `N` in the coordinates of the cut. -/
theorem submatrix_cutEquiv_embed_compl (N : Finset V)
    (L : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) :
    (embed Nᶜ L).submatrix (cutEquiv N) (cutEquiv N) = L ⊗ₖ (1 : Matrix (N → Fin q) (N → Fin q) ℂ) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  rw [submatrix_apply, cutEquiv_apply, cutEquiv_apply, embed_apply, restrict_compl_split,
    restrict_compl_split, kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero]
  exact if_congr (agreeOff_compl.trans agreeOn_split) rfl rfl

/-- The partial trace over the inside, in the coordinates of the cut and on the spins. -/
theorem embed_matPtrace2 (N : Finset V) (Y : Op V q) :
    embed Nᶜ (matPtrace2 (Y.submatrix (cutEquiv N) (cutEquiv N))) = Transport.ptrace N Y := by
  ext i j
  have h1 : (q : ℂ) ^ #N ≠ 0 := pow_card_ne_zero N i
  have h2 : ∀ (i : Word V q) (z : N → Fin q), cutEquiv N (Nᶜ.restrict i, z) =
      Function.updateFinset i N z := fun i z => by
    conv_rhs => rw [← split_restrict (Z := N) i, updateFinset_split]
    rfl
  rw [embed_apply, Transport.ptrace_apply, Matrix.smul_apply, expect_apply, smul_eq_mul, mul_ite,
    mul_zero, mul_inv_cancel_left₀ h1]
  refine if_congr agreeOff_compl ?_ rfl
  simp only [matPtrace2, submatrix_apply, h2]

/-- The Gram hypothesis of the insertion in both languages. -/
theorem norm_matPtrace2_sub_one [NeZero q] (N : Finset V) (Y : Op V q) :
    ‖matPtrace2 (Y.submatrix (cutEquiv N) (cutEquiv N)) - 1‖ = ‖Transport.ptrace N Y - 1‖ := by
  rw [← embed_matPtrace2, ← map_one (embed Nᶜ), ← map_sub, norm_embed]

end Insertion
end CutCoordinates

end GibbsDepth
