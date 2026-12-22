import GibbsDepth.Spectral
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 17.1: from a Gram estimate to an exact operation

* `exists_unitary_of_gram_eq`: two families of columns with equal Gram matrices are related by a
  unitary (the rule `W u_j = v_j` below Eq. (18)).
* `gram_match`: Lemma 23. If the two Gram matrices lie between `1/2` and `2` and differ by at most
  `η`, then `M = B W L` with `W` unitary and `B`, `B⁻¹` within `Cη` of the identity.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq n] [DecidableEq m] in
theorem vnorm_mulVec_sq (X : Matrix n m ℂ) (v : m → ℂ) :
    ((vnorm (X *ᵥ v) ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Xᴴ * X) *ᵥ v) := by
  rw [← trace_ket, ket, trace_vecMulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    dotProduct_comm]

omit [DecidableEq n] [DecidableEq m] in
theorem vnorm_eq_of_gram_eq {X Y : Matrix n m ℂ} (h : Xᴴ * X = Yᴴ * Y) (v : m → ℂ) :
    vnorm (X *ᵥ v) = vnorm (Y *ᵥ v) := by
  have h2 : vnorm (X *ᵥ v) ^ 2 = vnorm (Y *ᵥ v) ^ 2 := by
    have := vnorm_mulVec_sq X v
    rw [h, ← vnorm_mulVec_sq Y v] at this
    exact_mod_cast this
  exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h2

/-- Columns with equal pairwise inner products are related by a unitary. -/
theorem exists_unitary_of_gram_eq {X Y : Matrix n m ℂ} (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U ∈ unitary (Matrix n n ℂ), U * X = Y := by
  let TX : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := X.toEuclideanLin
  let TY : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := Y.toEuclideanLin
  have hn : ∀ v, ‖TX v‖ = ‖TY v‖ := fun v => vnorm_eq_of_gram_eq h v.ofLp
  obtain ⟨σ, hσ⟩ := TX.rangeRestrict.exists_rightInverse_of_surjective TX.range_rangeRestrict
  have hσ' : ∀ x : LinearMap.range TX, TX (σ x) = x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hσ x)
  let f : LinearMap.range TX →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { toLinearMap := TY ∘ₗ σ
      norm_map' := fun x => by
        change ‖TY (σ x)‖ = ‖x‖
        rw [← hn, hσ']; rfl }
  let F : EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ n := f.extend
  have hF : ∀ v, F (TX v) = TY v := by
    intro v
    have h1 : F (TX v) = f (TX.rangeRestrict v) := f.extend_apply (TX.rangeRestrict v)
    rw [h1]
    change TY (σ (TX.rangeRestrict v)) = TY v
    have h2 : ‖TY (σ (TX.rangeRestrict v) - v)‖ = 0 := by
      rw [← hn, map_sub, hσ']; simp
    rw [norm_eq_zero, map_sub, sub_eq_zero] at h2
    exact h2
  let U : Matrix n n ℂ := toEuclideanLin.symm F.toLinearMap
  have hU : ∀ v : EuclideanSpace ℂ n, toEuclideanLin U v = F v := fun v => by
    simp [U]
  refine ⟨U, ?_, ?_⟩
  · have h1 : Uᴴ * U = 1 := by
      ext i j
      have hinner := F.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      rw [← hU, ← hU, EuclideanSpace.inner_single_left] at hinner
      have e1 : ∀ k : n, (toEuclideanLin U (EuclideanSpace.single k 1)).ofLp = fun a => U a k := by
        intro k
        funext a
        simp [toLpLin_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct, e1, e1, dotProduct_comm] at hinner
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      rw [dotProduct] at hinner
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hinner
    exact Unitary.mem_iff.mpr ⟨h1, mul_eq_one_comm.mp h1⟩
  · apply toEuclideanLin.injective
    ext v : 1
    have : toEuclideanLin (U * X) v = toEuclideanLin U (toEuclideanLin X v) := by
      simp [toLpLin_apply, mulVec_mulVec]
    rw [this, hU]
    exact hF v

/-- The Gram matrix of `L` lies between `1/2` and `2`, as a quadratic form. -/
def GramBounds (L : Matrix n m ℂ) : Prop :=
  ∀ v : m → ℂ, vnorm v ^ 2 / 2 ≤ vnorm (L *ᵥ v) ^ 2 ∧ vnorm (L *ᵥ v) ^ 2 ≤ 2 * vnorm v ^ 2

/-- The two inequalities of Eq. (402) in the order of Hermitian matrices. -/
theorem gramBounds_iff (L : Matrix n m ℂ) :
    GramBounds L ↔ (((1 / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) ≤ Lᴴ * L ∧
      Lᴴ * L ≤ ((2 : ℝ) : ℂ) • (1 : Matrix m m ℂ)) := by
  have key : ∀ A : Matrix m m ℂ, A.IsHermitian → (A.PosSemidef ↔ ∀ v, 0 ≤ quad A v) := by
    intro A hA
    constructor
    · intro h v; exact h.re_dotProduct_nonneg v
    · intro h
      refine hA.posSemidef_iff_eigenvalues_nonneg.mpr fun i => ?_
      have := h (eigvec hA i)
      rwa [quad_eigvec] at this
  have hG : (Lᴴ * L).IsHermitian := isHermitian_conjTranspose_mul_self L
  have hc : ∀ c : ℝ, (((c : ℝ) : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := fun c => by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.le_iff, Matrix.le_iff, key _ (hG.sub (hc _)), key _ ((hc _).sub hG), ← forall_and]
  refine forall_congr' fun v => ?_
  rw [quad_sub, quad_sub, quad_real_smul, quad_real_smul, quad_one, quad_gram]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Lemma 23 (From a Gram estimate to an exact operation).** If `L` and `M` have Gram matrices
between `1/2` and `2` that differ by at most `η` in norm, then `M = B W L` exactly, with `W` unitary
and `B` invertible with `‖B - 1‖ + ‖B⁻¹ - 1‖ ≤ 6 η`. -/
theorem gram_match {L M : Matrix n m ℂ} (hL : GramBounds L) (hM : GramBounds M) {η : ℝ}
    (hη : ‖Lᴴ * L - Mᴴ * M‖ ≤ η) :
    ∃ B Binv W : Matrix n n ℂ, W ∈ unitary (Matrix n n ℂ) ∧ B * Binv = 1 ∧ Binv * B = 1 ∧
      M = B * W * L ∧ ‖B - 1‖ + ‖Binv - 1‖ ≤ 6 * η := by
  -- the Gram matrix of `M` is invertible
  set S : Matrix m m ℂ := Mᴴ * M with hS
  have hSh : S.IsHermitian := isHermitian_conjTranspose_mul_self M
  have hSu : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := (hM v).1
    have h2 : vnorm (M *ᵥ v) ^ 2 = 0 := by
      rw [← quad_gram, quad, ← hS, hv0]; simp
    have h3 : vnorm v = 0 := by nlinarith [vnorm_nonneg v]
    exact hv (vnorm_eq_zero.mp h3)
  have hinv : S⁻¹ * S = 1 := nonsing_inv_mul S hSu
  have hinvh : (S⁻¹)ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, hSh.eq]
  set D : Matrix n m ℂ := M * S⁻¹ with hD
  have hDM : Dᴴ * M = 1 := by
    rw [hD, conjTranspose_mul, hinvh, Matrix.mul_assoc, ← hS, hinv]
  have hMD : Mᴴ * D = 1 := by
    have := congrArg conjTranspose hDM
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this
  -- the projection onto the range of `M`
  have hproj : ∀ v : n → ℂ, vnorm (M *ᵥ (Dᴴ *ᵥ v)) ≤ vnorm v := by
    intro v
    have hP : (M * Dᴴ)ᴴ * (M * Dᴴ) = M * Dᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      calc D * Mᴴ * (M * Dᴴ) = M * (S⁻¹ * S) * Dᴴ := by
            rw [hD, hS]; simp only [Matrix.mul_assoc]
        _ = M * Dᴴ := by rw [hinv, Matrix.mul_one]
    have h1 : vnorm ((M * Dᴴ) *ᵥ v) ^ 2 ≤ vnorm v * vnorm ((M * Dᴴ) *ᵥ v) := by
      rw [← quad_gram, hP, quad]
      exact (Complex.re_le_norm _).trans (abs_inner_le _ _)
    rw [mulVec_mulVec]
    by_contra hlt
    push Not at hlt
    nlinarith [vnorm_nonneg v, vnorm_nonneg ((M * Dᴴ) *ᵥ v)]
  have hDv : ∀ v : n → ℂ, vnorm (Dᴴ *ᵥ v) ^ 2 ≤ 2 * vnorm v ^ 2 := by
    intro v
    have h1 := (hM (Dᴴ *ᵥ v)).1
    have h2 := pow_le_pow_left₀ (vnorm_nonneg _) (hproj v) 2
    linarith
  -- the corrected form on the output space
  set Δ : Matrix m m ℂ := Lᴴ * L - S with hΔ
  have hΔh : Δᴴ = Δ := by
    rw [hΔ, conjTranspose_sub, (isHermitian_conjTranspose_mul_self L).eq, hSh.eq]
  set Q : Matrix n n ℂ := 1 + D * Δ * Dᴴ with hQdef
  have hH : (D * Δ * Dᴴ).IsHermitian := by
    have := isHermitian_mul_mul_conjTranspose D (show Δ.IsHermitian from hΔh)
    exact this
  have hQ : Q.IsHermitian := isHermitian_one.add hH
  have hquad : ∀ v, quad (D * Δ * Dᴴ) v =
      vnorm (L *ᵥ (Dᴴ *ᵥ v)) ^ 2 - vnorm (M *ᵥ (Dᴴ *ᵥ v)) ^ 2 := by
    intro v
    have := quad_conj Δ Dᴴ v
    rw [conjTranspose_conjTranspose] at this
    rw [this, hΔ, quad_sub, quad_gram, hS, quad_gram]
  have hspec : ∀ i, 1 / 4 ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ 4 := by
    intro i
    have e := quad_eigvec hQ i
    have hv : vnorm (eigvec hQ i) = 1 := vnorm_eigvec hQ i
    generalize eigvec hQ i = v at e hv
    have e' : quad Q v = vnorm v ^ 2 + (vnorm (L *ᵥ (Dᴴ *ᵥ v)) ^ 2 - vnorm (M *ᵥ (Dᴴ *ᵥ v)) ^ 2) := by
      rw [hQdef, quad_add, quad_one, hquad]
    rw [e', hv] at e
    have h1 := hL (Dᴴ *ᵥ v)
    have h2 := hM (Dᴴ *ᵥ v)
    have h3 := pow_le_pow_left₀ (vnorm_nonneg _) (hproj v) 2
    rw [hv] at h3
    constructor <;> nlinarith
  have hMQM : Mᴴ * Q * M = Lᴴ * L := by
    calc Mᴴ * Q * M = Mᴴ * M + (Mᴴ * D) * Δ * (Dᴴ * M) := by
          rw [hQdef]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Lᴴ * L := by rw [hMD, hDM, Matrix.one_mul, Matrix.mul_one, hΔ]; abel
  have hQ1 : ‖Q - 1‖ ≤ 2 * η := by
    have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
    rw [hQdef, add_sub_cancel_left]
    refine norm_le_of_quad hH (by positivity) fun v => ?_
    have h1 := quad_conj Δ Dᴴ v
    rw [conjTranspose_conjTranspose] at h1
    rw [h1]
    refine (abs_quad_le _ _).trans ?_
    calc ‖Δ‖ * vnorm (Dᴴ *ᵥ v) ^ 2 ≤ η * (2 * vnorm v ^ 2) :=
          mul_le_mul hη (hDv v) (sq_nonneg _) hη0
      _ = 2 * η * vnorm v ^ 2 := by ring
  -- take square roots and extend the isometry
  obtain ⟨R, T, hR, -, hRT, hTR, hRR, hR1, hT1⟩ := sqrt_pair hQ hspec
  obtain ⟨W, hW, hWL⟩ := exists_unitary_of_gram_eq (X := L) (Y := R * M) (by
    rw [conjTranspose_mul, hR, ← hMQM, ← hRR]
    simp only [Matrix.mul_assoc])
  refine ⟨T, R, W, hW, hTR, hRT, ?_, by linarith⟩
  rw [Matrix.mul_assoc, hWL, ← Matrix.mul_assoc, hTR, Matrix.one_mul]

end GibbsDepth
