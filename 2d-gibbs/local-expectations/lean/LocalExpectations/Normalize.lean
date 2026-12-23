import LocalExpectations.NearList
import LocalExpectations.LocalWords
import GibbsDepth.PairedInformation
import GibbsDepth.LinkedOperations
import GibbsDepth.LinkedCutAux
import GibbsDepth.Insertion

/-!
# Section 7.3: the normal form of a branch vector (Lemma 9)

Let `φ` be the vector prepared from the initial word `w` by the gates of a list `l`, and let `g` be the next
gate. Lemma 9 replaces `g` by a unitary matrix `V` and a small correction, `g φ = c V (1 + R) φ`, Eq. (58),
and both matrices act near `g`. Here `V`, `R` and `c` are given by explicit formulas in the gates near `g`. So
they are local functions of the input if the gates are, and all inverses and roots have explicit bounds.

**The formulas.** Every index `j` has a gate `G j` that acts on a part of a fixed region `reg j`. Let `I ⊆ N`
be two sets of registers around `g`. In the application they are balls of the radii `ℓ` and `2 ℓ`.
* `T = collar`: the gates whose regions meet `N`, times the inverse of those whose regions do not meet `I`.
* `P = rangeProj = T Q (Q T† T Q + 1 - Q)⁻¹ Q T†`: the projection onto the range of `T Q`, where `Q` is the
  projection onto the initial word on `I`. The vector `φ` lies in this range.
* `L = completed = g P + (g⁻¹)† (1 - P)`, `V = unitPart = L |L|⁻¹`, `R = correction = (|L| / c - 1) P`.
* `c = scale`: the root of the mean of `g† g` in the vector of the gates whose regions lie inside `I`. The
  identity (58) holds for every `c > 0`, but `R` is small only for this number.
* `D_∂ = edge`: the near gates, times the inverse of those whose regions do not cross the boundary of `I`. It
  occurs only in the estimates.

**One gate.** `TorusList.lemma9` is Lemma 9 for registers on the torus. The general form is for any metric and
any two sets `I ⊆ N`. `Nested` collects the relations of the sets, `Nested.op_mulVec` is Eq. (58), and
`Nested.norm_correction_le` is the bound of `R` by the decay of correlations and the condition number of
`D_∂`. The bounds of all inverses and roots are in `gram_bounds`, `completed_bounds` and `scale_bounds`.

**The whole list.** `gprod_mulVec_eq_normal`: let `U` be the product of all matrices `V`. Then the vector is a
positive number times `U ∏ (1 + U_j† R_j U_j) |w⟩`, where `U_j` is the product of the matrices that act before
the gate `j`. A conjugation with `U` involves only the matrices that are met one after the other
(`conj_unitaries`). If the list is sorted into classes with disjoint patches (`exists_classes`), these are
few, and they are near (`spread_flatten_subset`). `TorusList.normal_form` puts everything together on the
torus.

**The boundary cost.** `exists_edge_le` is Eq. (59): for a ball of radius `ℓ` the condition number of `D_∂` is
at most `e^{κ ℓ}`, with a small `κ` for the list of a branch.

**The proof of the bound of `R`.** A vector in the range of `P` is `D_∂ C` applied to the vector `φ₀` of the
gates inside `I`, with an operator `C` off `I`. So the mean of `g† g` in it differs from the mean in `φ₀` only
by the correlation of `g† g` with an operator near or outside the boundary of `I`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open GibbsDepth.Reg (rootOf)
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
namespace Normal
open BranchDecay

/-! ### Positive matrices -/

section Positive
variable {n : Type*} [Fintype n] [DecidableEq n] {A P Q : Matrix n n ℂ}

omit [DecidableEq n] in
theorem posDef_of_quad_ge (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * vnorm v ^ 2 ≤ quad A v) : A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA, fun v hv => ?_⟩
  have h1 : 0 < vnorm v := lt_of_le_of_ne (vnorm_nonneg v) fun h => hv (vnorm_eq_zero.mp h.symm)
  have h2 : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := hA.im_star_dotProduct_mulVec_self v
  have h4 := h v
  rw [quad] at h4
  rw [Complex.lt_def]
  exact ⟨lt_of_lt_of_le (by positivity) h4, h2.symm⟩

/-- The inverse of a matrix with the lower bound `c`. -/
theorem norm_inv_le_of_quad_ge (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * vnorm v ^ 2 ≤ quad A v) : ‖A⁻¹‖ ≤ c⁻¹ := by
  have hu : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_of_quad_ge hA hc h).isUnit)
  have h1 : ∀ v, vnorm (A⁻¹ *ᵥ v) ≤ c⁻¹ * vnorm v := fun v => by
    set u := A⁻¹ *ᵥ v with hu'
    have h2 : A *ᵥ u = v := by rw [hu', mulVec_mulVec, hu, one_mulVec]
    have h3 := h u
    have h4 : quad A u ≤ vnorm u * vnorm v := by
      rw [quad, h2]; exact (Complex.re_le_norm _).trans (abs_inner_le _ _)
    rw [le_inv_mul_iff₀ hc]
    by_contra hneg
    push Not at hneg
    have h5 := vnorm_nonneg u
    rcases h5.eq_or_lt with h5 | h5
    · rw [← h5, mul_zero] at hneg
      exact absurd (vnorm_nonneg v) (not_le.mpr hneg)
    · nlinarith
  have h2 := norm_le_of_quad (A := (A⁻¹)ᴴ * A⁻¹) (isHermitian_conjTranspose_mul_self _) (c := c⁻¹ ^ 2)
    (by positivity) fun v => by
      rw [quad_gram, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nonneg _) (h1 v) 2
  rw [l2_opNorm_conjTranspose_mul_self, ← sq] at h2
  exact le_of_sq_le_sq h2 (by positivity)

theorem quad_one (v : n → ℂ) : quad (1 : Matrix n n ℂ) v = vnorm v ^ 2 := by
  rw [quad, one_mulVec, star_dotProduct_self, Complex.ofReal_re]

theorem isProj_one_sub (hQ : IsProj Q) : IsProj (1 - Q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ.sq, sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one, hQ.adj]

/-- Pythagoras for a projection. -/
theorem vnorm_proj_sq (hQ : IsProj Q) (v : n → ℂ) :
    vnorm (Q *ᵥ v) ^ 2 + vnorm ((1 - Q) *ᵥ v) ^ 2 = vnorm v ^ 2 := by
  have h1 := isProj_one_sub hQ
  rw [← quad_gram, ← quad_gram, hQ.adj, h1.adj, hQ.sq, h1.sq, ← quad_add, add_sub_cancel, quad_one]

theorem vnorm_mulVec_ge {T Ti : Matrix n n ℂ} (h : Ti * T = 1) {a : ℝ} (ha : ‖Ti‖ ≤ a) (v : n → ℂ) :
    vnorm v ≤ a * vnorm (T *ᵥ v) := by
  have h1 := vnorm_mulVec_le Ti (T *ᵥ v)
  rw [mulVec_mulVec, h, one_mulVec] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ha (vnorm_nonneg _))

end Positive

/-! ### The projection onto the range of `T Q` -/

section Range
variable {n : Type*} [Fintype n] [DecidableEq n] {T Ti Q : Matrix n n ℂ} {a : ℝ}

/-- `Q T† T Q + 1 - Q`. -/
def gramOf (T Q : Matrix n n ℂ) : Matrix n n ℂ := Q * Tᴴ * T * Q + (1 - Q)

/-- `T Q (Q T† T Q + 1 - Q)⁻¹ Q T†`. -/
def projOf (T Q : Matrix n n ℂ) : Matrix n n ℂ := T * Q * (gramOf T Q)⁻¹ * Q * Tᴴ

theorem gramOf_isHermitian (hQ : IsProj Q) : (gramOf T Q).IsHermitian := by
  rw [IsHermitian, gramOf, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hQ.adj]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hQ.adj, Matrix.mul_assoc]

theorem quad_gramOf (hQ : IsProj Q) (v : n → ℂ) :
    quad (gramOf T Q) v = vnorm (T *ᵥ (Q *ᵥ v)) ^ 2 + vnorm ((1 - Q) *ᵥ v) ^ 2 := by
  have h1 := isProj_one_sub hQ
  have e : gramOf T Q = (T * Q)ᴴ * (T * Q) + (1 - Q)ᴴ * (1 - Q) := by
    rw [h1.adj, h1.sq, gramOf, conjTranspose_mul, hQ.adj]
    simp only [Matrix.mul_assoc]
  rw [e, quad_add, quad_gram, quad_gram, mulVec_mulVec]

/-- The bounds for the first matrix that is inverted. -/
theorem gramOf_bounds (hQ : IsProj Q) (hT : Ti * T = 1) (ha : 1 ≤ a) (h1 : ‖T‖ ≤ a) (h2 : ‖Ti‖ ≤ a)
    (v : n → ℂ) : (a ^ 2)⁻¹ * vnorm v ^ 2 ≤ quad (gramOf T Q) v ∧
      quad (gramOf T Q) v ≤ a ^ 2 * vnorm v ^ 2 := by
  have h3 := vnorm_proj_sq hQ v
  have h4 := pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_ge hT h2 (Q *ᵥ v)) 2
  have h5 := pow_le_pow_left₀ (vnorm_nonneg _) ((vnorm_mulVec_le T (Q *ᵥ v)).trans
    (mul_le_mul_of_nonneg_right h1 (vnorm_nonneg _))) 2
  have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  rw [quad_gramOf hQ]
  rw [mul_pow] at h4 h5
  constructor
  · rw [inv_mul_le_iff₀ (by positivity), ← h3, mul_add]
    exact add_le_add h4 (le_mul_of_one_le_left (sq_nonneg _) ha2)
  · rw [← h3, mul_add]
    exact add_le_add h5 (le_mul_of_one_le_left (sq_nonneg _) ha2)

theorem gramOf_posDef (hQ : IsProj Q) (hT : Ti * T = 1) : (gramOf T Q).PosDef := by
  set a := max 1 (max ‖T‖ ‖Ti‖) with ha
  have h1 : 1 ≤ a := le_max_left _ _
  refine posDef_of_quad_ge (gramOf_isHermitian hQ) (c := (a ^ 2)⁻¹) (by positivity) fun v =>
    (gramOf_bounds hQ hT h1 ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) v).1

theorem norm_gramOf_inv_le (hQ : IsProj Q) (hT : Ti * T = 1) (ha : 1 ≤ a) (h1 : ‖T‖ ≤ a) (h2 : ‖Ti‖ ≤ a) :
    ‖(gramOf T Q)⁻¹‖ ≤ a ^ 2 := by
  have := norm_inv_le_of_quad_ge (gramOf_isHermitian hQ) (c := (a ^ 2)⁻¹) (by positivity)
    fun v => (gramOf_bounds hQ hT ha h1 h2 v).1
  rwa [inv_inv] at this

theorem gramOf_mul_inv (hQ : IsProj Q) (hT : Ti * T = 1) :
    gramOf T Q * (gramOf T Q)⁻¹ = 1 ∧ (gramOf T Q)⁻¹ * gramOf T Q = 1 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (gramOf_posDef hQ hT).isUnit
  exact ⟨Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h⟩

theorem gramOf_mul_proj (hQ : IsProj Q) :
    gramOf T Q * Q = Q * Tᴴ * T * Q ∧ Q * gramOf T Q = Q * Tᴴ * T * Q := by
  constructor
  · rw [gramOf, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hQ.sq, sub_self, add_zero,
      Matrix.mul_assoc _ Q, hQ.sq]
  · rw [gramOf, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hQ.sq, sub_self, add_zero]
    simp only [← Matrix.mul_assoc, hQ.sq]

/-- `P T Q = T Q`. -/
theorem projOf_mul (hQ : IsProj Q) (hT : Ti * T = 1) : projOf T Q * (T * Q) = T * Q := by
  obtain ⟨h1, h2⟩ := gramOf_mul_inv hQ hT
  have h3 := (gramOf_mul_proj (T := T) hQ).1
  calc projOf T Q * (T * Q) = T * Q * (gramOf T Q)⁻¹ * (Q * Tᴴ * T * Q) := by
        rw [projOf]; simp only [Matrix.mul_assoc]
    _ = T * Q * ((gramOf T Q)⁻¹ * gramOf T Q) * Q := by rw [← h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc, hQ.sq]

/-- **The matrix `P` is the orthogonal projection onto the range of `T Q`.** -/
theorem projOf_isProj (hQ : IsProj Q) (hT : Ti * T = 1) : IsProj (projOf T Q) := by
  refine ⟨?_, ?_⟩
  · have h1 := projOf_mul hQ hT
    calc projOf T Q * projOf T Q = projOf T Q * (T * Q) * ((gramOf T Q)⁻¹ * Q * Tᴴ) := by
          conv_lhs => rw [projOf]
          rw [projOf]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, projOf]; simp only [Matrix.mul_assoc]
  · have h1 : ((gramOf T Q)⁻¹)ᴴ = (gramOf T Q)⁻¹ := by
      rw [conjTranspose_nonsing_inv, (gramOf_isHermitian hQ).eq]
    simp only [projOf, conjTranspose_mul, conjTranspose_conjTranspose, h1, hQ.adj, Matrix.mul_assoc]

/-- Every vector in the range of `P` has the form `T Q u`. -/
theorem projOf_mulVec (v : n → ℂ) : ∃ u, projOf T Q *ᵥ v = T *ᵥ (Q *ᵥ u) :=
  ⟨((gramOf T Q)⁻¹ * Q * Tᴴ) *ᵥ v, by
    rw [mulVec_mulVec, mulVec_mulVec, projOf]; simp only [Matrix.mul_assoc]⟩

end Range

/-! ### The completion of `g P` -/

section Completion
variable {n : Type*} [Fintype n] [DecidableEq n] {g gi P : Matrix n n ℂ} {a : ℝ}

/-- `L = g P + (g⁻¹)† (1 - P)`. -/
def completedOf (g gi P : Matrix n n ℂ) : Matrix n n ℂ := g * P + giᴴ * (1 - P)

/-- `|L|`. -/
def modulusOf (L : Matrix n n ℂ) : Matrix n n ℂ := rootOf (Lᴴ * L)

/-- `V = L |L|⁻¹`. -/
def unitOf (L : Matrix n n ℂ) : Matrix n n ℂ := L * (modulusOf L)⁻¹

/-- `R = (|L| / c - 1) P`. -/
def correctionOf (c : ℝ) (L P : Matrix n n ℂ) : Matrix n n ℂ := (((c⁻¹ : ℝ) : ℂ) • modulusOf L - 1) * P

/-- The two parts of `L v` are orthogonal. -/
theorem vnorm_completedOf_sq (hP : IsProj P) (hg : gi * g = 1) (v : n → ℂ) :
    vnorm (completedOf g gi P *ᵥ v) ^ 2 = vnorm (g *ᵥ (P *ᵥ v)) ^ 2 + vnorm (giᴴ *ᵥ ((1 - P) *ᵥ v)) ^ 2 := by
  have h1 := isProj_one_sub hP
  have h2 : gᴴ * giᴴ = 1 := by rw [← conjTranspose_mul, hg, conjTranspose_one]
  have h3 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP.sq, sub_self]
  have h3' : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP.sq, sub_self]
  have e : (completedOf g gi P)ᴴ * completedOf g gi P =
      (g * P)ᴴ * (g * P) + (giᴴ * (1 - P))ᴴ * (giᴴ * (1 - P)) := by
    have h4 : (g * P)ᴴ * (giᴴ * (1 - P)) = 0 := by
      calc _ = P * (gᴴ * giᴴ) * (1 - P) := by rw [conjTranspose_mul, hP.adj]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h2, Matrix.mul_one, h3]
    have h5 : (giᴴ * (1 - P))ᴴ * (g * P) = 0 := by
      calc _ = (1 - P) * (gi * g) * P := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose, h1.adj]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hg, Matrix.mul_one, h3']
    rw [completedOf, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h4, h5, add_zero,
      zero_add]
  rw [← quad_gram, e, quad_add, quad_gram, quad_gram, mulVec_mulVec, mulVec_mulVec]

/-- The bounds for the second matrix whose root is taken. -/
theorem completedOf_bounds (hP : IsProj P) (hg : gi * g = 1) (ha : 0 < a) (h1 : ‖g‖ ≤ a) (h2 : ‖gi‖ ≤ a)
    (v : n → ℂ) : (a ^ 2)⁻¹ * vnorm v ^ 2 ≤ quad ((completedOf g gi P)ᴴ * completedOf g gi P) v ∧
      quad ((completedOf g gi P)ᴴ * completedOf g gi P) v ≤ a ^ 2 * vnorm v ^ 2 := by
  have h3 := vnorm_proj_sq hP v
  have hg' : gᴴ * giᴴ = 1 := by rw [← conjTranspose_mul, hg, conjTranspose_one]
  have h1' : ‖gᴴ‖ ≤ a := (l2_opNorm_conjTranspose g).trans_le h1
  have h2' : ‖giᴴ‖ ≤ a := (l2_opNorm_conjTranspose gi).trans_le h2
  have h4 := pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_ge hg h2 (P *ᵥ v)) 2
  have h5 := pow_le_pow_left₀ (vnorm_nonneg _) ((vnorm_mulVec_le g (P *ᵥ v)).trans
    (mul_le_mul_of_nonneg_right h1 (vnorm_nonneg _))) 2
  have h6 := pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_ge hg' h1' ((1 - P) *ᵥ v)) 2
  have h7 := pow_le_pow_left₀ (vnorm_nonneg _) ((vnorm_mulVec_le giᴴ ((1 - P) *ᵥ v)).trans
    (mul_le_mul_of_nonneg_right h2' (vnorm_nonneg _))) 2
  rw [quad_gram, vnorm_completedOf_sq hP hg]
  rw [mul_pow] at h4 h5 h6 h7
  constructor
  · rw [inv_mul_le_iff₀ (by positivity), ← h3, mul_add]; exact add_le_add h4 h6
  · rw [← h3, mul_add]; exact add_le_add h5 h7

theorem completedOf_posDef (hP : IsProj P) (hg : gi * g = 1) :
    ((completedOf g gi P)ᴴ * completedOf g gi P).PosDef := by
  set a := max 1 (max ‖g‖ ‖gi‖) with ha
  have h1 : 1 ≤ a := le_max_left _ _
  exact posDef_of_quad_ge (isHermitian_conjTranspose_mul_self _) (c := (a ^ 2)⁻¹) (by positivity) fun v =>
    (completedOf_bounds hP hg (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) v).1

section Modulus
variable {L : Matrix n n ℂ}

theorem modulusOf_posDef (h : (Lᴴ * L).PosDef) : (modulusOf L).PosDef := Reg.rootOf_posDef h

theorem modulusOf_mul_self (L : Matrix n n ℂ) : modulusOf L * modulusOf L = Lᴴ * L :=
  Reg.rootOf_mul_self (posSemidef_conjTranspose_mul_self L)

theorem vnorm_modulusOf (L : Matrix n n ℂ) (v : n → ℂ) : vnorm (modulusOf L *ᵥ v) = vnorm (L *ᵥ v) := by
  have h1 : (modulusOf L)ᴴ = modulusOf L := (Reg.rootOf_isHermitian _).eq
  have h2 : vnorm (modulusOf L *ᵥ v) ^ 2 = vnorm (L *ᵥ v) ^ 2 := by
    rw [← quad_gram, ← quad_gram, h1, modulusOf_mul_self]
  exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h2

theorem modulusOf_mul_inv (h : (Lᴴ * L).PosDef) :
    modulusOf L * (modulusOf L)⁻¹ = 1 ∧ (modulusOf L)⁻¹ * modulusOf L = 1 := by
  have h1 := (Matrix.isUnit_iff_isUnit_det _).mp (modulusOf_posDef h).isUnit
  exact ⟨Matrix.mul_nonsing_inv _ h1, Matrix.nonsing_inv_mul _ h1⟩

/-- **The polar factor is unitary.** -/
theorem unitOf_mem_unitary (h : (Lᴴ * L).PosDef) : unitOf L ∈ unitary (Matrix n n ℂ) := by
  obtain ⟨h1, h2⟩ := modulusOf_mul_inv h
  have h0 : (modulusOf L)ᴴ = modulusOf L := (Reg.rootOf_isHermitian _).eq
  have h3 : ((modulusOf L)⁻¹)ᴴ = (modulusOf L)⁻¹ := by rw [conjTranspose_nonsing_inv, h0]
  have h4 : (unitOf L)ᴴ * unitOf L = 1 := by
    calc (unitOf L)ᴴ * unitOf L = (modulusOf L)⁻¹ * (Lᴴ * L) * (modulusOf L)⁻¹ := by
          rw [unitOf, conjTranspose_mul, h3]; simp only [Matrix.mul_assoc]
      _ = ((modulusOf L)⁻¹ * modulusOf L) * (modulusOf L * (modulusOf L)⁻¹) := by
          rw [← modulusOf_mul_self]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  rw [Unitary.mem_iff]
  exact ⟨h4, mul_eq_one_comm.mp h4⟩

theorem unitOf_mul_modulusOf (h : (Lᴴ * L).PosDef) : unitOf L * modulusOf L = L := by
  rw [unitOf, Matrix.mul_assoc, (modulusOf_mul_inv h).2, Matrix.mul_one]

theorem norm_le_of_vnorm {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, vnorm (A *ᵥ v) ≤ c * vnorm v) :
    ‖A‖ ≤ c := by
  have h2 := norm_le_of_quad (A := Aᴴ * A) (isHermitian_conjTranspose_mul_self _) (c := c ^ 2)
    (by positivity) fun v => by
      rw [quad_gram, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nonneg _) (h v) 2
  rw [l2_opNorm_conjTranspose_mul_self, ← sq] at h2
  exact le_of_sq_le_sq h2 hc

end Modulus

/-- The bounds for `|L|` and its inverse. -/
theorem norm_modulusOf_le (hP : IsProj P) (hg : gi * g = 1) (ha : 0 < a) (h1 : ‖g‖ ≤ a) (h2 : ‖gi‖ ≤ a) :
    ‖modulusOf (completedOf g gi P)‖ ≤ a ∧ ‖(modulusOf (completedOf g gi P))⁻¹‖ ≤ a := by
  have hb := completedOf_bounds hP hg ha h1 h2
  have hpd := completedOf_posDef hP hg
  constructor
  · refine norm_le_of_vnorm ha.le fun v => ?_
    have h3 := (hb v).2
    rw [quad_gram, ← mul_pow] at h3
    rw [vnorm_modulusOf]
    exact le_of_sq_le_sq h3 (by have := vnorm_nonneg v; positivity)
  · refine norm_le_of_vnorm ha.le fun v => ?_
    set u := (modulusOf (completedOf g gi P))⁻¹ *ᵥ v with hu
    have h3 := (hb u).1
    have h4 : modulusOf (completedOf g gi P) *ᵥ u = v := by
      rw [hu, mulVec_mulVec, (modulusOf_mul_inv hpd).1, one_mulVec]
    rw [quad_gram, ← vnorm_modulusOf (completedOf g gi P), h4, inv_mul_le_iff₀ (by positivity),
      ← mul_pow] at h3
    exact le_of_sq_le_sq h3 (by have := vnorm_nonneg v; positivity)

/-- `|L|` commutes with `P`. -/
theorem commute_modulusOf (hP : IsProj P) (hg : gi * g = 1) : Commute P (modulusOf (completedOf g gi P)) := by
  have h1 := isProj_one_sub hP
  have h2 : gᴴ * giᴴ = 1 := by rw [← conjTranspose_mul, hg, conjTranspose_one]
  have e1 : completedOf g gi P * P = g * P := by
    rw [completedOf, Matrix.add_mul, Matrix.mul_assoc, hP.sq, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hP.sq, sub_self, Matrix.mul_zero, add_zero]
  have e2 : (completedOf g gi P)ᴴ * (g * P) = P * gᴴ * g * P := by
    rw [completedOf, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hP.adj, h1.adj, Matrix.add_mul]
    have h3 : (1 - P) * gi * (g * P) = 0 := by
      calc _ = (1 - P) * (gi * g) * P := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hg, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP.sq, sub_self]
    rw [h3, add_zero]; simp only [Matrix.mul_assoc]
  have e3 : (completedOf g gi P)ᴴ * completedOf g gi P * P = P * gᴴ * g * P := by
    rw [Matrix.mul_assoc, e1, e2]
  have h4 : Commute P ((completedOf g gi P)ᴴ * completedOf g gi P) := by
    have h5 := congrArg conjTranspose e3
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.adj] at h5
    have h6 : (P * gᴴ * g * P)ᴴ = P * gᴴ * g * P := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.adj, Matrix.mul_assoc]
    rw [h6] at h5
    exact h5.trans e3.symm
  rw [modulusOf, Reg.rootOf_eq (posSemidef_conjTranspose_mul_self _)]
  exact LinkedOperations.commute_hermFn _ h4 _

/-- **Eq. (58) for a vector in the range of `P`.** -/
theorem mulVec_eq_unitOf (hP : IsProj P) (hg : gi * g = 1) {c : ℝ} (hc : 0 < c) {v : n → ℂ}
    (hv : P *ᵥ v = v) :
    g *ᵥ v = (c : ℂ) • ((unitOf (completedOf g gi P) *
      (1 + correctionOf c (completedOf g gi P) P)) *ᵥ v) := by
  have hpd := completedOf_posDef hP hg
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e1 : completedOf g gi P * P = g * P := by
    rw [completedOf, Matrix.add_mul, Matrix.mul_assoc, hP.sq, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hP.sq, sub_self, Matrix.mul_zero, add_zero]
  have e2 : (1 + correctionOf c (completedOf g gi P) P) *ᵥ v =
      ((c⁻¹ : ℝ) : ℂ) • (modulusOf (completedOf g gi P) *ᵥ v) := by
    rw [correctionOf, add_mulVec, one_mulVec, ← mulVec_mulVec, hv, sub_mulVec, one_mulVec, smul_mulVec]
    abel
  rw [← mulVec_mulVec, e2, mulVec_smul, mulVec_mulVec, unitOf_mul_modulusOf hpd, smul_smul,
    Complex.ofReal_inv, mul_inv_cancel₀ hc', one_smul]
  calc g *ᵥ v = (g * P) *ᵥ v := by rw [← mulVec_mulVec, hv]
    _ = _ := by rw [← e1, ← mulVec_mulVec, hv]

/-- **The size of the correction.** It is small if `P (g† g - c²) P` is small. -/
theorem norm_correctionOf_le (hP : IsProj P) (hg : gi * g = 1) {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε)
    (h : ∀ v, |vnorm (g *ᵥ (P *ᵥ v)) ^ 2 - c ^ 2 * vnorm (P *ᵥ v) ^ 2| ≤ ε * vnorm (P *ᵥ v) ^ 2) :
    ‖correctionOf c (completedOf g gi P) P‖ ≤ ε / c ^ 2 := by
  set L := completedOf g gi P with hL
  set S := ((c⁻¹ : ℝ) : ℂ) • modulusOf L with hS
  have hcomm := commute_modulusOf hP hg
  have hM := Reg.rootOf_posSemidef (Lᴴ * L)
  have hSh : Sᴴ = S := by
    rw [hS, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1; exact hM.1.eq
  have e1 : L * P = g * P := by
    rw [hL, completedOf, Matrix.add_mul, Matrix.mul_assoc, hP.sq, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hP.sq, sub_self, Matrix.mul_zero, add_zero]
  -- `S ≥ 0`, so `S + 1` does not decrease norms
  have hge : ∀ v, vnorm v ≤ vnorm ((S + 1) *ᵥ v) := fun v => by
    have h1 : vnorm ((S + 1) *ᵥ v) ^ 2 = vnorm (S *ᵥ v) ^ 2 + 2 * quad S v + vnorm v ^ 2 := by
      have e : (S + 1)ᴴ * (S + 1) = Sᴴ * S + ((2 : ℝ) : ℂ) • S + 1 := by
        rw [conjTranspose_add, conjTranspose_one, hSh]
        push_cast
        rw [two_smul]; noncomm_ring
      rw [← quad_gram, e, quad_add, quad_add, quad_gram, quad_real_smul, quad_one]
    have h2 : 0 ≤ quad S v := by
      rw [hS, quad_real_smul]
      refine mul_nonneg (by positivity) ?_
      exact (Complex.le_def.mp ((posSemidef_iff_dotProduct_mulVec.mp hM).2 v)).1
    refine le_of_sq_le_sq ?_ (vnorm_nonneg _)
    rw [h1]; nlinarith [sq_nonneg (vnorm (S *ᵥ v))]
  -- `(S + 1) R = c⁻² P (g† g - c²) P`
  set K := ((c⁻¹ ^ 2 : ℝ) : ℂ) • ((g * P)ᴴ * (g * P)) - P with hK
  have hSS : S * S = ((c⁻¹ ^ 2 : ℝ) : ℂ) • (Lᴴ * L) := by
    rw [hS, Matrix.smul_mul, Matrix.mul_smul, modulusOf_mul_self, smul_smul]; congr 1; push_cast; ring
  have e2 : (S + 1) * correctionOf c L P = K := by
    have h1 : (S + 1) * ((S - 1) * P) = S * S * P - P := by noncomm_ring
    have h2 : Lᴴ * L * P = (g * P)ᴴ * (g * P) := by
      have h3 : P * (Lᴴ * L) = Lᴴ * L * P := by
        rw [← modulusOf_mul_self]; exact (hcomm.mul_right hcomm).eq
      calc Lᴴ * L * P = Lᴴ * L * (P * P) := by rw [hP.sq]
        _ = P * (Lᴴ * L) * P := by rw [h3]; simp only [Matrix.mul_assoc]
        _ = (L * P)ᴴ * (L * P) := by rw [conjTranspose_mul, hP.adj]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1]
    rw [correctionOf, ← hS, h1, hSS, Matrix.smul_mul, h2]
  have hKh : K.IsHermitian := by
    rw [IsHermitian, hK, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (isHermitian_conjTranspose_mul_self (g * P)).eq, hP.adj]
  have hKn : ‖K‖ ≤ ε / c ^ 2 := by
    refine norm_le_of_quad hKh (by positivity) fun v => ?_
    have h1 : quad K v = (c ^ 2)⁻¹ * (vnorm (g *ᵥ (P *ᵥ v)) ^ 2 - c ^ 2 * vnorm (P *ᵥ v) ^ 2) := by
      have h2 : quad P v = vnorm (P *ᵥ v) ^ 2 := by rw [← quad_gram, hP.adj, hP.sq]
      rw [hK, quad_sub, quad_real_smul, quad_gram, h2, ← mulVec_mulVec]
      field_simp
    have h3 : vnorm (P *ᵥ v) ^ 2 ≤ vnorm v ^ 2 := by
      have := vnorm_proj_sq hP v
      nlinarith [sq_nonneg (vnorm ((1 - P) *ᵥ v))]
    rw [h1, abs_mul, abs_of_pos (by positivity), div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h v).trans (mul_le_mul_of_nonneg_left h3 hε)) (by positivity)
  refine (norm_le_of_vnorm (by positivity) fun v => ?_).trans (le_refl _)
  refine (hge _).trans ?_
  rw [mulVec_mulVec, e2]
  exact (vnorm_mulVec_le K v).trans (mul_le_mul_of_nonneg_right hKn (vnorm_nonneg v))

end Completion

/-! ### Lists that are cut at the boundary of a set -/

section Cut
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {reg : ι → Finset V} {G : ι → Gate V q}
  {I I' N Z : Finset V} {l : List ι} {j : ι}

/-- A cone is the union of the cones of the points. -/
theorem mem_reach_iff {l : List (Gate V q)} {y : V} : y ∈ reach l Z ↔ ∃ i ∈ Z, y ∈ reach l {i} := by
  refine ⟨fun hy => ?_, fun ⟨i, hi, hy⟩ => reach_mono (List.Sublist.refl l) (singleton_subset_iff.mpr hi) hy⟩
  induction l generalizing y with
  | nil => exact ⟨y, hy, mem_singleton_self y⟩
  | cons g l ih =>
    rw [reach] at hy
    split_ifs at hy with hd
    · obtain ⟨i, hi, h1⟩ := ih hy
      exact ⟨i, hi, reach_subset_cons g l {i} h1⟩
    · rcases mem_union.mp hy with hy | hy
      · obtain ⟨i, hi, h1⟩ := ih hy
        exact ⟨i, hi, reach_subset_cons g l {i} h1⟩
      · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨i, hi, h1⟩ := ih hz2
        exact ⟨i, hi, supp_subset_reach (Finset.not_disjoint_iff.mpr ⟨z, hz1, h1⟩) hy⟩

/-- The gates whose regions do not meet `I`. -/
def outerPart (reg : ι → Finset V) (I : Finset V) (l : List ι) : List ι :=
  l.filter fun j => Disjoint (reg j) I

/-- The gates whose regions meet `I` and lie inside `I`. -/
def innerPart (reg : ι → Finset V) (I : Finset V) (l : List ι) : List ι :=
  l.filter fun j => ¬ Disjoint (reg j) I ∧ reg j ⊆ I

/-- The gates whose regions do not cross the boundary of `I`. -/
def uncrossed (reg : ι → Finset V) (I : Finset V) (l : List ι) : List ι :=
  l.filter fun j => Disjoint (reg j) I ∨ reg j ⊆ I

/-- All gates, times the inverse of the outer ones. -/
def collarOn (reg : ι → Finset V) (G : ι → Gate V q) (I : Finset V) (l : List ι) : Op V q :=
  gprod (l.map G) * ginv ((outerPart reg I l).map G)

/-- All gates, times the inverse of those that do not cross the boundary of `I`. -/
def edgeOn (reg : ι → Finset V) (G : ι → Gate V q) (I : Finset V) (l : List ι) : Op V q :=
  gprod (l.map G) * ginv ((uncrossed reg I l).map G)

theorem collarOn_cons_of_outer (h : Disjoint (reg j) I) :
    collarOn reg G I (j :: l) = (G j).op * collarOn reg G I l * (G j).inv := by
  rw [collarOn, collarOn, outerPart, List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons,
    gprod_cons, ginv_cons]
  simp only [outerPart, Matrix.mul_assoc]

theorem collarOn_cons_of_not_outer (h : ¬ Disjoint (reg j) I) :
    collarOn reg G I (j :: l) = (G j).op * collarOn reg G I l := by
  rw [collarOn, collarOn, outerPart, List.filter_cons_of_neg (by simpa using h), List.map_cons, gprod_cons,
    Matrix.mul_assoc]
  rfl

/-- The collar acts on the cone of a set that contains the other gates. -/
theorem supportedOn_collarOn (hI : ∀ j ∈ l, ¬ Disjoint (reg j) I → (G j).supp ⊆ I') :
    SupportedOn (reach (l.map G) I') (collarOn reg G I l) := by
  induction l with
  | nil =>
    have e : collarOn reg G I [] = 1 := by simp [collarOn, outerPart]
    rw [e]; exact SupportedOn.one _
  | cons j l ih =>
    have ih := ih fun j' hj' => hI j' (List.mem_cons_of_mem _ hj')
    rw [List.map_cons]
    by_cases h : Disjoint (reg j) I
    · rw [collarOn_cons_of_outer h, reach]
      split_ifs with h1
      · rwa [gate_conj_of_disjoint ih h1]
      · exact (((G j).supp_op.mono subset_union_right).mul (ih.mono subset_union_left)).mul
          ((G j).supp_inv.mono subset_union_right)
    · rw [collarOn_cons_of_not_outer h]
      have h1 := (hI j List.mem_cons_self h).trans (subset_reach ((G j) :: l.map G) I')
      exact ((G j).supp_op.mono h1).mul (ih.mono (reach_subset_cons _ _ _))

/-- **Only the gates near the cone matter for the collar.** -/
theorem collarOn_filter (hI : I ⊆ I') (hs : ∀ j ∈ l, (G j).supp ⊆ reg j)
    (hI' : ∀ j ∈ l, ¬ Disjoint (reg j) I → (G j).supp ⊆ I') (hN : reach (l.map G) I' ⊆ N) :
    collarOn reg G I (l.filter fun j => ¬ Disjoint (reg j) N) = collarOn reg G I l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hI'' := fun j' hj' => hI' j' (List.mem_cons_of_mem j hj')
    have hN' : reach (l.map G) I' ⊆ N := (reach_subset_cons _ _ _).trans hN
    have ih := ih (fun j' hj' => hs j' (List.mem_cons_of_mem _ hj')) hI'' hN'
    by_cases h : Disjoint (reg j) N
    · have h1 : Disjoint (reg j) I := h.mono_right ((hI.trans (subset_reach _ _)).trans hN')
      rw [List.filter_cons_of_neg (by simpa using h), ih, collarOn_cons_of_outer h1,
        gate_conj_of_disjoint (supportedOn_collarOn hI'')
          ((h.mono_right hN').mono_left (hs j List.mem_cons_self))]
    · rw [List.filter_cons_of_pos (by simpa using h)]
      by_cases h1 : Disjoint (reg j) I
      · rw [collarOn_cons_of_outer h1, collarOn_cons_of_outer h1, ih]
      · rw [collarOn_cons_of_not_outer h1, collarOn_cons_of_not_outer h1, ih]

/-- The list is the collar times the outer gates. -/
theorem collarOn_mul_outer : collarOn reg G I l * gprod ((outerPart reg I l).map G) = gprod (l.map G) := by
  rw [collarOn, Matrix.mul_assoc, ginv_mul_gprod, Matrix.mul_one]

theorem inv_mul_collarOn :
    (gprod ((outerPart reg I l).map G) * ginv (l.map G)) * collarOn reg G I l = 1 := by
  rw [collarOn, Matrix.mul_assoc, ← Matrix.mul_assoc (ginv (l.map G)), ginv_mul_gprod, Matrix.one_mul,
    gprod_mul_ginv]

/-- The inner and the outer gates commute. -/
theorem gprod_uncrossed (hs : ∀ j ∈ l, (G j).supp ⊆ reg j) : gprod ((uncrossed reg I l).map G) =
    gprod ((innerPart reg I l).map G) * gprod ((outerPart reg I l).map G) := by
  have h1 := gprod_eq_filter_mul_filter (fun j => decide (¬ Disjoint (reg j) I)) G (uncrossed reg I l) ?_
  · rw [h1]
    congr 3
    · rw [uncrossed, List.filter_filter, innerPart]
      refine List.filter_congr fun j _ => ?_
      by_cases h2 : Disjoint (reg j) I <;> simp [h2]
    · rw [uncrossed, List.filter_filter, outerPart]
      refine List.filter_congr fun j _ => ?_
      by_cases h2 : Disjoint (reg j) I <;> simp [h2]
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro a b ha hb _ h2 h3
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    have h4 : Disjoint (reg a) I := by simpa using h2
    have h5 : reg b ⊆ I := by
      have h6 : ¬ Disjoint (reg b) I := by simpa using h3
      have h7 : Disjoint (reg b) I ∨ reg b ⊆ I := by simpa using hb2
      exact h7.resolve_left h6
    exact Gate.commute (((h4.mono_right h5)).mono (hs a ha1) (hs b hb1))

/-- The collar is the edge times the inner gates. -/
theorem collarOn_eq_edgeOn_mul (hs : ∀ j ∈ l, (G j).supp ⊆ reg j) :
    collarOn reg G I l = edgeOn reg G I l * gprod ((innerPart reg I l).map G) := by
  have h1 := gprod_uncrossed (I := I) hs
  have h2 : ginv ((uncrossed reg I l).map G) =
      ginv ((outerPart reg I l).map G) * ginv ((innerPart reg I l).map G) := by
    rw [← ginv_append]; exact ginv_congr (by rw [h1, gprod_append])
  rw [collarOn, edgeOn, h2]
  simp only [Matrix.mul_assoc, ginv_mul_gprod, Matrix.mul_one]

theorem edgeOn_mul_inv : edgeOn reg G I l * (gprod ((uncrossed reg I l).map G) * ginv (l.map G)) = 1 ∧
    (gprod ((uncrossed reg I l).map G) * ginv (l.map G)) * edgeOn reg G I l = 1 := by
  constructor
  · rw [edgeOn, Matrix.mul_assoc, ← Matrix.mul_assoc (ginv ((uncrossed reg I l).map G)), ginv_mul_gprod,
      Matrix.one_mul, gprod_mul_ginv]
  · rw [edgeOn, Matrix.mul_assoc, ← Matrix.mul_assoc (ginv (l.map G)), ginv_mul_gprod, Matrix.one_mul,
      gprod_mul_ginv]

theorem edgeOn_cons_of_uncrossed (h : Disjoint (reg j) I ∨ reg j ⊆ I) :
    edgeOn reg G I (j :: l) = (G j).op * edgeOn reg G I l * (G j).inv := by
  rw [edgeOn, edgeOn, uncrossed, List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons,
    gprod_cons, ginv_cons]
  simp only [uncrossed, Matrix.mul_assoc]

theorem edgeOn_cons_of_crossed (h : ¬ (Disjoint (reg j) I ∨ reg j ⊆ I)) :
    edgeOn reg G I (j :: l) = (G j).op * edgeOn reg G I l := by
  rw [edgeOn, edgeOn, uncrossed, List.filter_cons_of_neg (by simpa using h), List.map_cons, gprod_cons,
    Matrix.mul_assoc]
  rfl

/-- **The edge acts near the boundary**: on the cones of the regions that cross it. -/
theorem exists_supportedOn_edgeOn (hs : ∀ j ∈ l, (G j).supp ⊆ reg j) :
    ∃ Z, SupportedOn Z (edgeOn reg G I l) ∧ ∀ y ∈ Z, ∃ i, y ∈ reach (l.map G) {i} ∧
      ∃ j ∈ l, i ∈ reg j ∧ ¬ (Disjoint (reg j) I ∨ reg j ⊆ I) := by
  induction l with
  | nil =>
    have e : edgeOn reg G I [] = 1 := by simp [edgeOn, uncrossed]
    exact ⟨∅, by rw [e]; exact SupportedOn.one _, fun y hy => absurd hy (notMem_empty y)⟩
  | cons j l ih =>
    obtain ⟨Z, h1, h2⟩ := ih fun j' hj' => hs j' (List.mem_cons_of_mem _ hj')
    have lift : ∀ y ∈ Z, ∃ i, y ∈ reach ((j :: l).map G) {i} ∧
        ∃ j' ∈ j :: l, i ∈ reg j' ∧ ¬ (Disjoint (reg j') I ∨ reg j' ⊆ I) := fun y hy => by
      obtain ⟨i, h3, j', hj', h4⟩ := h2 y hy
      exact ⟨i, reach_subset_cons _ _ _ h3, j', List.mem_cons_of_mem _ hj', h4⟩
    by_cases h : Disjoint (reg j) I ∨ reg j ⊆ I
    · rw [edgeOn_cons_of_uncrossed h]
      by_cases hd : Disjoint (G j).supp Z
      · exact ⟨Z, by rwa [gate_conj_of_disjoint h1 hd], lift⟩
      · refine ⟨Z ∪ (G j).supp, (((G j).supp_op.mono subset_union_right).mul (h1.mono subset_union_left)).mul
          ((G j).supp_inv.mono subset_union_right), fun y hy => ?_⟩
        rcases mem_union.mp hy with hy | hy
        · exact lift y hy
        · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
          obtain ⟨i, h3, j', hj', h4⟩ := h2 z hz2
          refine ⟨i, ?_, j', List.mem_cons_of_mem _ hj', h4⟩
          rw [List.map_cons]
          exact supp_subset_reach (Finset.not_disjoint_iff.mpr ⟨z, hz1, h3⟩) hy
    · rw [edgeOn_cons_of_crossed h]
      refine ⟨Z ∪ (G j).supp, ((G j).supp_op.mono subset_union_right).mul (h1.mono subset_union_left),
        fun y hy => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact lift y hy
      · exact ⟨y, subset_reach _ _ (mem_singleton_self y), j, List.mem_cons_self,
          hs j List.mem_cons_self hy, h⟩

end Cut

/-! ### Vectors that are the initial word on a set -/

section Words
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Finset V} {w : Word V q}

theorem blank_mulVec_single (I : Finset V) (w : Word V q) :
    Insertion.blank I w *ᵥ Pi.single w 1 = (Pi.single w 1 : Word V q → ℂ) := by
  funext i
  rw [Insertion.blank, mulVec_diagonal]
  by_cases h : i = w
  · subst h; rw [if_pos (AgreeOn.refl I i), one_mul]
  · rw [Pi.single_eq_of_ne h, mul_zero]

/-- Gates off `I` keep the initial word on `I`. -/
theorem blank_mulVec_gprod {m : List (Gate V q)} (h : ∀ g ∈ m, Disjoint g.supp I) :
    Insertion.blank I w *ᵥ (gprod m *ᵥ Pi.single w 1) = gprod m *ᵥ Pi.single w 1 := by
  have h1 : SupportedOn Iᶜ (gprod m) := by
    induction m with
    | nil => rw [gprod_nil]; exact SupportedOn.one _
    | cons g m ih =>
      rw [gprod_cons]
      refine (g.supp_op.mono fun x hx => ?_).mul (ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
      exact mem_compl.mpr (Finset.disjoint_left.mp (h g List.mem_cons_self) hx)
  have h2 := ((Insertion.supportedOn_blank I w).commute h1 disjoint_compl_right).eq
  rw [mulVec_mulVec, h2, ← mulVec_mulVec, blank_mulVec_single]

/-- **A vector that is the initial word on `I`** is made from the initial word by an operator off `I`. This
operator multiplies the norm of every vector that is the initial word off `I` by a constant `t`, and its norm
is at most `t`. -/
theorem exists_column (I : Finset V) (w : Word V q) (u : Word V q → ℂ) :
    ∃ (C : Op V q) (t : ℝ), 0 ≤ t ∧ SupportedOn Iᶜ C ∧ C *ᵥ Pi.single w 1 = Insertion.blank I w *ᵥ u ∧
      ‖C‖ ≤ t ∧ ∀ φ : Word V q → ℂ, Insertion.blank Iᶜ w *ᵥ φ = φ → vnorm (C *ᵥ φ) = t * vnorm φ := by
  set Z := Iᶜ with hZ
  set χ : (Z → Fin q) → ℂ := fun a => u (Function.updateFinset w Z a) with hχ
  set e : (Z → Fin q) → ℂ := Pi.single (Z.restrict w) 1 with he
  set C : Op V q := embed Z (vecMulVec χ e) with hC
  have hes : star e = e := by
    funext a
    by_cases h : a = Z.restrict w
    · subst h; simp [he]
    · simp [he, h]
  have hgram : Cᴴ * C = ((vnorm χ ^ 2 : ℝ) : ℂ) • Insertion.blank Z w := by
    have h1 : (vecMulVec χ e)ᴴ * vecMulVec χ e = ((vnorm χ ^ 2 : ℝ) : ℂ) • vecMulVec e e := by
      rw [conjTranspose_vecMulVec, hes, vecMulVec_mul_vecMulVec, star_dotProduct_self, vecMulVec_smul]
    have h2 : embed Z (vecMulVec e e) = Insertion.blank Z w := by
      ext i j
      rw [embed_apply, Insertion.blank_apply, vecMulVec_apply]
      by_cases h : i = j ∧ AgreeOn Z i w
      · obtain ⟨rfl, h3⟩ := h
        rw [if_pos (AgreeOff.refl Z i), if_pos ⟨rfl, h3⟩, he, agreeOn_iff_restrict.mp h3]
        simp
      · rw [if_neg h]
        split_ifs with h3
        · by_cases h4 : Z.restrict i = Z.restrict w
          · have h5 : Z.restrict j ≠ Z.restrict w := fun h5 =>
              h ⟨h3.eq_of_agreeOn (agreeOn_iff_restrict.mpr (h4.trans h5.symm)), agreeOn_iff_restrict.mpr h4⟩
            rw [he, Pi.single_eq_of_ne h5, mul_zero]
          · rw [he, Pi.single_eq_of_ne h4, zero_mul]
        · rfl
    rw [hC, ← embed_conjTranspose, ← map_mul, h1, map_smul, h2]
  refine ⟨C, vnorm χ, vnorm_nonneg _, supportedOn_embed _ _, ?_, ?_, fun φ hφ => ?_⟩
  · funext i
    rw [mulVec_single_one, col_apply, hC, embed_apply, Insertion.blank, mulVec_diagonal, vecMulVec_apply, he,
      Pi.single_eq_same, mul_one]
    by_cases h : AgreeOff Z i w
    · have h1 : AgreeOn I i w := agreeOff_compl.mp h
      rw [if_pos h, if_pos h1, one_mul, hχ]
      beta_reduce
      rw [h.symm.updateFinset_restrict]
    · have h1 : ¬ AgreeOn I i w := fun h1 => h (agreeOff_compl.mpr h1)
      rw [if_neg h, if_neg h1, zero_mul]
  · have h1 : ‖C‖ * ‖C‖ ≤ vnorm χ ^ 2 := by
      rw [← l2_opNorm_conjTranspose_mul_self, hgram, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Insertion.blank_isProj Z w).norm_le_one
    rw [← sq] at h1
    exact le_of_sq_le_sq h1 (vnorm_nonneg _)
  · have h1 : vnorm (C *ᵥ φ) ^ 2 = (vnorm χ * vnorm φ) ^ 2 := by
      have h2 : quad (Insertion.blank Z w) φ = vnorm φ ^ 2 := by
        rw [quad, hφ, star_dotProduct_self, Complex.ofReal_re]
      rw [← quad_gram, hgram, quad_real_smul, h2, mul_pow]
    exact (pow_left_inj₀ (vnorm_nonneg _) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _)) two_ne_zero).mp h1

end Words

/-! ### Lemma 9 for one gate -/

section Defs
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (reg : ι → Finset V) (G : ι → Gate V q)
  (w : Word V q) (I N : Finset V) (g : Gate V q) (l : List ι)

/-- The gates whose regions meet `N`. -/
def nearPart : List ι := l.filter fun j => ¬ Disjoint (reg j) N

/-- `T`: the near gates, times the inverse of those whose regions do not meet `I`. -/
def collar : Op V q := collarOn reg G I (nearPart reg N l)

/-- `P = T Q (Q T† T Q + 1 - Q)⁻¹ Q T†`: the projection onto the range of `T Q`. Here `Q` is the projection
onto the initial word on `I`. -/
def rangeProj : Op V q := projOf (collar reg G I N l) (Insertion.blank I w)

/-- `c`: the root of the mean of `g† g` in the vector of the gates whose regions lie inside `I`. -/
def scale : ℝ :=
  √(vecMean (gprod ((innerPart reg I (nearPart reg N l)).map G) *ᵥ Pi.single w 1) (g.opᴴ * g.op)).re

/-- `L = g P + (g⁻¹)† (1 - P)`. -/
def completed : Op V q := completedOf g.op g.inv (rangeProj reg G w I N l)

/-- `V = L |L|⁻¹`. -/
def unitPart : Op V q := unitOf (completed reg G w I N g l)

/-- `R = (|L| / c - 1) P`. -/
def correction (c : ℝ) : Op V q := correctionOf c (completed reg G w I N g l) (rangeProj reg G w I N l)

/-- `D_∂`: the near gates, times the inverse of those whose regions do not cross the boundary of `I`. -/
def edge : Op V q := edgeOn reg G I (nearPart reg N l)

/-- **The sets of Lemma 9.** The gate `G j` acts on a part of the region `reg j`. Every gate whose region
meets `I` acts inside `I'`, and the cone of `I'` stays inside `N`. -/
structure Nested (I' : Finset V) : Prop where
  supp : ∀ j ∈ l, (G j).supp ⊆ reg j
  subset : I ⊆ I'
  meets : ∀ j ∈ l, ¬ Disjoint (reg j) I → (G j).supp ⊆ I'
  cone : reach (l.map G) I' ⊆ N

end Defs

section OneGate
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {reg : ι → Finset V} {G : ι → Gate V q}
  {w : Word V q} {I I' N : Finset V} {g : Gate V q} {l : List ι} {c : ℝ}

theorem Nested.subset_out (h : Nested reg G I N l I') : I ⊆ N :=
  h.subset.trans ((subset_reach _ _).trans h.cone)

theorem Nested.collar_eq (h : Nested reg G I N l I') : collar reg G I N l = collarOn reg G I l :=
  collarOn_filter h.subset h.supp h.meets h.cone

theorem Nested.supportedOn_collar (h : Nested reg G I N l I') : SupportedOn N (collar reg G I N l) := by
  rw [h.collar_eq]; exact (supportedOn_collarOn h.meets).mono h.cone

theorem collar_inv_mul : (collar reg G I N l)⁻¹ * collar reg G I N l = 1 := by
  have h := inv_mul_collarOn (reg := reg) (G := G) (I := I) (l := nearPart reg N l)
  rw [collar, Matrix.inv_eq_left_inv h, h]

theorem edge_inv_mul : (edge reg G I N l)⁻¹ * edge reg G I N l = 1 := by
  have h := (edgeOn_mul_inv (reg := reg) (G := G) (I := I) (l := nearPart reg N l)).2
  rw [edge, Matrix.inv_eq_left_inv h, h]

theorem rangeProj_isProj : IsProj (rangeProj reg G w I N l) :=
  projOf_isProj (Insertion.blank_isProj I w) collar_inv_mul

/-- The vector before the gate lies in the range of `P`. -/
theorem Nested.rangeProj_mulVec (h : Nested reg G I N l I') : rangeProj reg G w I N l *ᵥ
    (gprod (l.map G) *ᵥ Pi.single w 1) = gprod (l.map G) *ᵥ Pi.single w 1 := by
  have h1 : Insertion.blank I w *ᵥ (gprod ((outerPart reg I l).map G) *ᵥ Pi.single w 1) =
      gprod ((outerPart reg I l).map G) *ᵥ Pi.single w 1 := by
    refine blank_mulVec_gprod fun a ha => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h2, h3⟩ := List.mem_filter.mp hj
    exact (show Disjoint (reg j) I by simpa using h3).mono_left (h.supp j h2)
  have h2 : gprod (l.map G) *ᵥ Pi.single w 1 = (collar reg G I N l * Insertion.blank I w) *ᵥ
      (gprod ((outerPart reg I l).map G) *ᵥ Pi.single w 1) := by
    rw [← mulVec_mulVec, h1, mulVec_mulVec, h.collar_eq, collarOn_mul_outer]
  rw [h2, mulVec_mulVec, rangeProj, projOf_mul (Insertion.blank_isProj I w) collar_inv_mul]

/-- **The matrix `V` is unitary.** -/
theorem unitPart_mem_unitary : unitPart reg G w I N g l ∈ unitary (Op V q) :=
  unitOf_mem_unitary (completedOf_posDef rangeProj_isProj g.inv_op)

/-- **Eq. (58)**: `g φ = c V (1 + R) φ` for the vector `φ` before the gate, with any number `c > 0`. -/
theorem Nested.op_mulVec (h : Nested reg G I N l I') (hc : 0 < c) :
    g.op *ᵥ (gprod (l.map G) *ᵥ Pi.single w 1) = (c : ℂ) •
      ((unitPart reg G w I N g l * (1 + correction reg G w I N g l c)) *ᵥ
        (gprod (l.map G) *ᵥ Pi.single w 1)) :=
  mulVec_eq_unitOf rangeProj_isProj g.inv_op hc h.rangeProj_mulVec

theorem Nested.supportedOn_rangeProj (h : Nested reg G I N l I') :
    SupportedOn N (rangeProj reg G w I N l) := by
  have h1 := h.supportedOn_collar
  have h2 : SupportedOn N (Insertion.blank I w) := (Insertion.supportedOn_blank I w).mono h.subset_out
  have h3 : SupportedOn N (gramOf (collar reg G I N l) (Insertion.blank I w)) :=
    (((h2.mul h1.conjTranspose).mul h1).mul h2).add ((SupportedOn.one N).sub h2)
  exact (((h1.mul h2).mul h3.inv).mul h2).mul h1.conjTranspose

theorem Nested.supportedOn_completed (h : Nested reg G I N l I') (hg : g.supp ⊆ N) :
    SupportedOn N (completed reg G w I N g l) := by
  have h1 := h.supportedOn_rangeProj (w := w)
  exact ((g.supp_op.mono hg).mul h1).add ((g.supp_inv.mono hg).conjTranspose.mul ((SupportedOn.one N).sub h1))

theorem Nested.supportedOn_modulus (h : Nested reg G I N l I') (hg : g.supp ⊆ N) :
    SupportedOn N (modulusOf (completed reg G w I N g l)) := by
  have h1 := h.supportedOn_completed (w := w) hg
  have h2 := posSemidef_conjTranspose_mul_self (completed reg G w I N g l)
  rw [modulusOf, Reg.rootOf_eq h2]
  exact LinkedCutAux.supportedOn_of_commute fun B hB =>
    LinkedOperations.commute_hermFn h2.1 (hB.commute (h1.conjTranspose.mul h1) disjoint_compl_left) _

/-- **The matrix `V` acts on `N`.** -/
theorem Nested.supportedOn_unitPart (h : Nested reg G I N l I') (hg : g.supp ⊆ N) :
    SupportedOn N (unitPart reg G w I N g l) :=
  (h.supportedOn_completed hg).mul (h.supportedOn_modulus hg).inv

/-- **The matrix `R` acts on `N`.** -/
theorem Nested.supportedOn_correction (h : Nested reg G I N l I') (hg : g.supp ⊆ N) :
    SupportedOn N (correction reg G w I N g l c) :=
  (((h.supportedOn_modulus hg).smul _).sub (SupportedOn.one N)).mul h.supportedOn_rangeProj

end OneGate

/-! ### The size of the correction -/

section Mean
variable {n : Type*} [Fintype n] [DecidableEq n] {φ : n → ℂ} {A g gi : Matrix n n ℂ}

omit [DecidableEq n] in
theorem vnorm_pos_of_ne (hφ : φ ≠ 0) : 0 < vnorm φ :=
  lt_of_le_of_ne (vnorm_nonneg φ) fun h => hφ (vnorm_eq_zero.mp h.symm)

/-- The mean of `g† g`. -/
theorem vecMean_gram (g : Matrix n n ℂ) (φ : n → ℂ) :
    vecMean φ (gᴴ * g) = ((vnorm (g *ᵥ φ) ^ 2 / vnorm φ ^ 2 : ℝ) : ℂ) := by
  have h1 : star φ ⬝ᵥ ((gᴴ * g) *ᵥ φ) = ((vnorm (g *ᵥ φ) ^ 2 : ℝ) : ℂ) := by
    rw [← star_dotProduct_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [vecMean, h1, star_dotProduct_self, Complex.ofReal_div]

theorem quad_eq_vecMean (hφ : φ ≠ 0) (A : Matrix n n ℂ) : quad A φ = vnorm φ ^ 2 * (vecMean φ A).re := by
  have h0 : ((vnorm φ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (vnorm_pos_of_ne hφ).ne'
  rw [quad, ← Complex.re_ofReal_mul, vecMean, star_dotProduct_self, mul_div_cancel₀ _ h0]

theorem vecMean_gram_bounds (hφ : φ ≠ 0) (hg : gi * g = 1) :
    0 < (vecMean φ (gᴴ * g)).re ∧ 1 ≤ ‖gi‖ ^ 2 * (vecMean φ (gᴴ * g)).re ∧
      (vecMean φ (gᴴ * g)).re ≤ ‖g‖ ^ 2 := by
  have h0 := vnorm_pos_of_ne hφ
  have h1 := vnorm_mulVec_ge hg le_rfl φ
  have h2 : 0 < vnorm (g *ᵥ φ) := by
    by_contra hneg
    have h3 : vnorm (g *ᵥ φ) = 0 := le_antisymm (not_lt.mp hneg) (vnorm_nonneg _)
    rw [h3, mul_zero] at h1; linarith
  rw [vecMean_gram, Complex.ofReal_re]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ h0.le h1 2
  · rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_le g φ) 2

end Mean

/-- An ordered product of gates inside `I` acts on `I`. -/
theorem supportedOn_gprod {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {I : Finset V} {m : List (Gate V q)}
    (h : ∀ a ∈ m, a.supp ⊆ I) : SupportedOn I (gprod m) := by
  induction m with
  | nil => rw [gprod_nil]; exact SupportedOn.one _
  | cons a m ih =>
    rw [gprod_cons]
    exact (a.supp_op.mono (h a List.mem_cons_self)).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

section Size
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {reg : ι → Finset V} {G : ι → Gate V q}
  {w : Word V q} {I I' N : Finset V} {g : Gate V q} {l : List ι} {a b : ℝ}

theorem scale_sq : scale reg G w I N g l ^ 2 =
    (vecMean (gprod ((innerPart reg I (nearPart reg N l)).map G) *ᵥ Pi.single w 1) (g.opᴴ * g.op)).re :=
  Real.sq_sqrt (vecMean_gram_bounds (NearList.gprod_mulVec_ne _ w) g.inv_op).1.le

theorem scale_pos : 0 < scale reg G w I N g l :=
  Real.sqrt_pos.mpr (vecMean_gram_bounds (NearList.gprod_mulVec_ne _ w) g.inv_op).1

/-- **The bounds for the number `c`.** -/
theorem scale_bounds (ha : 0 < a) (h1 : ‖g.op‖ ≤ a) (h2 : ‖g.inv‖ ≤ a) :
    a⁻¹ ≤ scale reg G w I N g l ∧ scale reg G w I N g l ≤ a := by
  obtain ⟨h3, h4, h5⟩ := vecMean_gram_bounds (NearList.gprod_mulVec_ne
    ((innerPart reg I (nearPart reg N l)).map G) w) g.inv_op
  rw [← scale_sq] at h4 h5
  have h6 := scale_pos (reg := reg) (G := G) (w := w) (I := I) (N := N) (g := g) (l := l)
  constructor
  · rw [inv_le_iff_one_le_mul₀ ha]
    have h7 : 1 ≤ (scale reg G w I N g l * a) ^ 2 := by
      rw [mul_comm, mul_pow]
      exact h4.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _))
    exact (one_le_sq_iff₀ (by positivity)).mp h7
  · exact (pow_le_pow_iff_left₀ h6.le (norm_nonneg _) two_ne_zero).mp h5 |>.trans h1

/-- **The first matrix that is inverted**, `G = Q T† T Q + 1 - Q`, lies between `a⁻²` and `a²`. -/
theorem gram_bounds (ha : 1 ≤ a) (h1 : ‖collar reg G I N l‖ ≤ a) (h2 : ‖(collar reg G I N l)⁻¹‖ ≤ a) :
    (∀ v, (a ^ 2)⁻¹ * vnorm v ^ 2 ≤ quad (gramOf (collar reg G I N l) (Insertion.blank I w)) v ∧
      quad (gramOf (collar reg G I N l) (Insertion.blank I w)) v ≤ a ^ 2 * vnorm v ^ 2) ∧
    ‖(gramOf (collar reg G I N l) (Insertion.blank I w))⁻¹‖ ≤ a ^ 2 :=
  ⟨gramOf_bounds (Insertion.blank_isProj I w) collar_inv_mul ha h1 h2,
    norm_gramOf_inv_le (Insertion.blank_isProj I w) collar_inv_mul ha h1 h2⟩

/-- **The second matrix**, `L† L`, lies between `b⁻²` and `b²`, if `b` bounds the gate and its inverse. The
root `|L|` and its inverse are bounded by `b`. -/
theorem completed_bounds (hb : 0 < b) (h1 : ‖g.op‖ ≤ b) (h2 : ‖g.inv‖ ≤ b) :
    (∀ v, (b ^ 2)⁻¹ * vnorm v ^ 2 ≤ quad ((completed reg G w I N g l)ᴴ * completed reg G w I N g l) v ∧
      quad ((completed reg G w I N g l)ᴴ * completed reg G w I N g l) v ≤ b ^ 2 * vnorm v ^ 2) ∧
    ‖modulusOf (completed reg G w I N g l)‖ ≤ b ∧ ‖(modulusOf (completed reg G w I N g l))⁻¹‖ ≤ b :=
  ⟨completedOf_bounds rangeProj_isProj g.inv_op hb h1 h2,
    norm_modulusOf_le rangeProj_isProj g.inv_op hb h1 h2⟩

/-- **The mean of `g† g` in a vector of the range of `P`** differs little from `c²`. The distance `m`
separates the gate from the complement of `I` and from the cones of the regions that cross the boundary of
`I`. -/
theorem Nested.abs_sub_le (h : Nested reg G I N l I') {dist : V → V → ℕ} (hd : IsDist dist) {ξ : ℝ}
    (hdec : PartsDecay dist ξ w (l.map G)) {m : ℕ} (hm : 0 < m)
    (h1 : ∀ y, y ∉ I → ∀ z ∈ g.supp, m ≤ dist y z)
    (h2 : ∀ j ∈ l, ¬ (Disjoint (reg j) I ∨ reg j ⊆ I) → ∀ i ∈ reg j, ∀ y ∈ reach (l.map G) {i},
      ∀ z ∈ g.supp, m ≤ dist y z) (v : Word V q → ℂ) :
    |vnorm (g.op *ᵥ (rangeProj reg G w I N l *ᵥ v)) ^ 2 -
        scale reg G w I N g l ^ 2 * vnorm (rangeProj reg G w I N l *ᵥ v) ^ 2| ≤
      (2 + 3 * #g.supp) * ‖g.op‖ ^ 2 * (‖edge reg G I N l‖ * ‖(edge reg G I N l)⁻¹‖) ^ 2 *
        Real.exp (-(m / ξ)) * vnorm (rangeProj reg G w I N l *ᵥ v) ^ 2 := by
  set near := nearPart reg N l with hnear
  have hsub : near.Sublist l := List.filter_sublist
  have hs : ∀ j ∈ near, (G j).supp ⊆ reg j := fun j hj => h.supp j (hsub.subset hj)
  set inner := (innerPart reg I near).map G with hinner
  set φ : Word V q → ℂ := gprod inner *ᵥ Pi.single w 1 with hφdef
  have hφ : φ ≠ 0 := NearList.gprod_mulVec_ne _ w
  set E := edge reg G I N l with hE
  obtain ⟨u, hu⟩ := projOf_mulVec (T := collar reg G I N l) (Q := Insertion.blank I w) v
  obtain ⟨C, t, ht, hC1, hC2, hC3, hC4⟩ := exists_column I w u
  -- the gates inside `I`
  have hin : ∀ a ∈ inner, a.supp ⊆ I := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h3, h4⟩ := List.mem_filter.mp hj
    have h5 : ¬ Disjoint (reg j) I ∧ reg j ⊆ I := by simpa using h4
    exact (hs j h3).trans h5.2
  have hcomm : gprod inner * C = C * gprod inner :=
    ((supportedOn_gprod hin).commute hC1 disjoint_compl_right).eq
  have hφw : Insertion.blank Iᶜ w *ᵥ φ = φ := blank_mulVec_gprod fun a ha =>
    (disjoint_compl_right (a := I)).mono_left (hin a ha)
  -- the vector
  have hv : rangeProj reg G w I N l *ᵥ v = (E * C) *ᵥ φ := by
    have h3 : collar reg G I N l = E * gprod inner := collarOn_eq_edgeOn_mul hs
    rw [rangeProj, hu, ← hC2, h3, mulVec_mulVec, hφdef, mulVec_mulVec, Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc]
  rw [hv]
  set K := E * C with hK
  -- the supports
  obtain ⟨Z, hZ1, hZ2⟩ := exists_supportedOn_edgeOn (I := I) hs
  have hKs : SupportedOn (Z ∪ Iᶜ) K := (hZ1.mono subset_union_left).mul (hC1.mono subset_union_right)
  have hdist : ∀ y ∈ Z ∪ Iᶜ, ∀ z ∈ g.supp, m ≤ dist y z := fun y hy z hz => by
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨i, h3, j, hj, h4, h5⟩ := hZ2 y hy
      exact h2 j (hsub.subset hj) h5 i h4 y (reach_mono (hsub.map G) Subset.rfl h3) z hz
    · exact h1 y (mem_compl.mp hy) z hz
  have hdis : Disjoint (Z ∪ Iᶜ) g.supp := hd.disjoint hm hdist
  set B := g.opᴴ * g.op with hB
  have hBs : SupportedOn g.supp B := g.supp_op.conjTranspose.mul g.supp_op
  have hKB : Kᴴ * B * K = Kᴴ * K * B := by
    rw [Matrix.mul_assoc, (hBs.commute hKs hdis.symm).eq, ← Matrix.mul_assoc]
  -- the covariance
  have hcov := hdec inner (((List.filter_sublist).trans hsub).map G) (Z ∪ Iᶜ) g.supp (Kᴴ * K) B m
    (hKs.conjTranspose.mul hKs) hBs hdist
  have e1 : vnorm (g.op *ᵥ (K *ᵥ φ)) ^ 2 = vnorm φ ^ 2 * (vecMean φ (Kᴴ * K * B)).re := by
    rw [← quad_eq_vecMean hφ, ← hKB, ← quad_gram, ← hB, quad_conj]
  have e2 : vnorm (K *ᵥ φ) ^ 2 = vnorm φ ^ 2 * (vecMean φ (Kᴴ * K)).re := by
    rw [← quad_eq_vecMean hφ, quad_gram]
  have e3 : (vecCov φ (Kᴴ * K) B).re =
      (vecMean φ (Kᴴ * K * B)).re - (vecMean φ (Kᴴ * K)).re * scale reg G w I N g l ^ 2 := by
    rw [scale_sq, ← hB, vecCov, Complex.sub_re, hB, vecMean_gram, vecMean_gram, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  have e4 : vnorm (g.op *ᵥ (K *ᵥ φ)) ^ 2 - scale reg G w I N g l ^ 2 * vnorm (K *ᵥ φ) ^ 2 =
      vnorm φ ^ 2 * (vecCov φ (Kᴴ * K) B).re := by rw [e1, e2, e3]; ring
  -- the norms
  have h5 : ‖Kᴴ * K‖ ≤ (‖E‖ * t) ^ 2 := by
    rw [l2_opNorm_conjTranspose_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hC3 (norm_nonneg _))) 2
  have h6 : ‖B‖ = ‖g.op‖ ^ 2 := by rw [hB, l2_opNorm_conjTranspose_mul_self, sq]
  have h7 : (t * vnorm φ) ^ 2 ≤ ‖E⁻¹‖ ^ 2 * vnorm (K *ᵥ φ) ^ 2 := by
    rw [← hC4 φ hφw, ← mul_pow, hK, ← mulVec_mulVec]
    exact pow_le_pow_left₀ (vnorm_nonneg _) (vnorm_mulVec_ge edge_inv_mul le_rfl _) 2
  rw [e4, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h8 : 0 ≤ (2 + 3 * (#g.supp : ℝ)) * ‖g.op‖ ^ 2 * Real.exp (-(m / ξ)) := by positivity
  calc vnorm φ ^ 2 * |(vecCov φ (Kᴴ * K) B).re|
      ≤ vnorm φ ^ 2 * ((2 + 3 * #g.supp) * (‖E‖ * t) ^ 2 * ‖g.op‖ ^ 2 * Real.exp (-(m / ξ))) := by
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hcov.trans ?_)) (sq_nonneg _)
        rw [h6]; gcongr
    _ = (2 + 3 * #g.supp) * ‖g.op‖ ^ 2 * Real.exp (-(m / ξ)) * (‖E‖ ^ 2 * (t * vnorm φ) ^ 2) := by ring
    _ ≤ (2 + 3 * #g.supp) * ‖g.op‖ ^ 2 * Real.exp (-(m / ξ)) *
          (‖E‖ ^ 2 * (‖E⁻¹‖ ^ 2 * vnorm (K *ᵥ φ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)) h8
    _ = _ := by ring

/-- **The size of the correction**, for any number `c'` near `c`. -/
theorem Nested.norm_correction_le (h : Nested reg G I N l I') {dist : V → V → ℕ} (hd : IsDist dist) {ξ : ℝ}
    (hdec : PartsDecay dist ξ w (l.map G)) {m : ℕ} (hm : 0 < m)
    (h1 : ∀ y, y ∉ I → ∀ z ∈ g.supp, m ≤ dist y z)
    (h2 : ∀ j ∈ l, ¬ (Disjoint (reg j) I ∨ reg j ⊆ I) → ∀ i ∈ reg j, ∀ y ∈ reach (l.map G) {i},
      ∀ z ∈ g.supp, m ≤ dist y z) {c' δ : ℝ} (hc : 0 < c')
    (hδ : |scale reg G w I N g l ^ 2 - c' ^ 2| ≤ δ) :
    ‖correction reg G w I N g l c'‖ ≤ ((2 + 3 * #g.supp) * ‖g.op‖ ^ 2 *
      (‖edge reg G I N l‖ * ‖(edge reg G I N l)⁻¹‖) ^ 2 * Real.exp (-(m / ξ)) + δ) / c' ^ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  refine norm_correctionOf_le rangeProj_isProj g.inv_op hc (by positivity) fun v => ?_
  have h3 := h.abs_sub_le hd hdec hm h1 h2 v
  set p := vnorm (rangeProj reg G w I N l *ᵥ v) ^ 2 with hp
  have hp0 : 0 ≤ p := sq_nonneg _
  have e : vnorm (g.op *ᵥ (rangeProj reg G w I N l *ᵥ v)) ^ 2 - c' ^ 2 * p =
      (vnorm (g.op *ᵥ (rangeProj reg G w I N l *ᵥ v)) ^ 2 - scale reg G w I N g l ^ 2 * p) +
        (scale reg G w I N g l ^ 2 - c' ^ 2) * p := by ring
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add h3 ?_)
  rw [abs_mul, abs_of_nonneg hp0]
  exact mul_le_mul_of_nonneg_right hδ hp0

end Size

/-! ### The normal form of the whole list -/

section List
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The product of the numbers `c`. The data of an entry may depend on the entries that act before it, so they
are functions of the entry and of the rest of the list. -/
def scales (c : ι → List ι → ℝ) : List ι → ℝ
  | [] => 1
  | j :: l => c j l * scales c l

/-- The product `V₁ V₂ ⋯ V_N` of the unitary matrices. -/
def unitaries (U : ι → List ι → Op V q) : List ι → Op V q
  | [] => 1
  | j :: l => U j l * unitaries U l

/-- The corrections, conjugated by the unitary matrices that act before them. -/
def corrections (U R : ι → List ι → Op V q) : List ι → List (Op V q)
  | [] => []
  | j :: l => (unitaries U l)ᴴ * R j l * unitaries U l :: corrections U R l

variable {U R : ι → List ι → Op V q} {c : ι → List ι → ℝ} {G : ι → Gate V q} {φ : Word V q → ℂ}

theorem scales_pos (hc : ∀ j l, 0 < c j l) (l : List ι) : 0 < scales c l := by
  induction l with
  | nil => exact one_pos
  | cons j l ih => exact mul_pos (hc j l) ih

theorem unitaries_mem_unitary (hU : ∀ j l, U j l ∈ unitary (Op V q)) (l : List ι) :
    unitaries U l ∈ unitary (Op V q) := by
  induction l with
  | nil => exact one_mem _
  | cons j l ih => exact mul_mem (hU j l) ih

theorem length_corrections (l : List ι) : (corrections U R l).length = l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [corrections, List.length_cons, ih, List.length_cons]

/-- **The normal form of the vector** (Section 7.3). If every gate satisfies Eq. (58) on the vector before it,
then the vector is a positive number times the product of all unitary matrices times the product of the
factors `1 + U† R U`. -/
theorem gprod_mulVec_eq_normal (hU : ∀ j l, U j l ∈ unitary (Op V q)) {gs : List ι}
    (h : ∀ l₁ j l₂, gs = l₁ ++ j :: l₂ → (G j).op *ᵥ (gprod (l₂.map G) *ᵥ φ) =
      (c j l₂ : ℂ) • ((U j l₂ * (1 + R j l₂)) *ᵥ (gprod (l₂.map G) *ᵥ φ))) :
    gprod (gs.map G) *ᵥ φ = (scales c gs : ℂ) •
      ((unitaries U gs * ((corrections U R gs).map (1 + ·)).prod) *ᵥ φ) := by
  induction gs with
  | nil => simp [scales, unitaries, corrections]
  | cons j l ih =>
    have ih := ih fun l₁ j' l₂ e => h (j :: l₁) j' l₂ (by rw [e, List.cons_append])
    have hW : unitaries U l * (unitaries U l)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem (unitaries_mem_unitary hU l)
    set W := unitaries U l with hWdef
    set F := ((corrections U R l).map (1 + ·)).prod with hF
    have e1 : (1 + R j l) * W = W * (1 + Wᴴ * R j l * W) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
      congr 1
      calc R j l * W = 1 * (R j l * W) := (Matrix.one_mul _).symm
        _ = _ := by rw [← hW]; simp only [Matrix.mul_assoc]
    rw [List.map_cons, gprod_cons, ← mulVec_mulVec, h [] j l rfl, ih, mulVec_smul, smul_smul, scales,
      unitaries, corrections, List.map_cons, List.prod_cons, Complex.ofReal_mul]
    congr 1
    rw [mulVec_mulVec]
    congr 1
    calc U j l * (1 + R j l) * (W * F) = U j l * ((1 + R j l) * W) * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1]; simp only [Matrix.mul_assoc]; rfl

end List

/-! ### Conjugation by the unitary matrices -/

section Hits
variable {ι Y : Type*} [DecidableEq Y] {P : ι → Finset Y}

/-- The entries that are met one after the other, with the rest of the list behind them. The set grows by the
patches of these entries. The first entry comes first. -/
def hits (P : ι → Finset Y) : List ι → Finset Y → List (ι × List ι)
  | [], _ => []
  | j :: l, Z => if Disjoint (P j) Z then hits P l Z else (j, l) :: hits P l (Z ∪ P j)

/-- The set after all these steps. -/
def spread (P : ι → Finset Y) : List ι → Finset Y → Finset Y
  | [], Z => Z
  | j :: l, Z => if Disjoint (P j) Z then spread P l Z else spread P l (Z ∪ P j)

theorem subset_spread (l : List ι) (Z : Finset Y) : Z ⊆ spread P l Z := by
  induction l generalizing Z with
  | nil => exact Subset.rfl
  | cons j l ih =>
    rw [spread]
    split_ifs
    exacts [ih Z, subset_union_left.trans (ih _)]

/-- The patches of the entries that are met lie in the final set. -/
theorem patch_subset_spread (l : List ι) (Z : Finset Y) : ∀ p ∈ hits P l Z, P p.1 ⊆ spread P l Z := by
  induction l generalizing Z with
  | nil => intro p hp; simp [hits] at hp
  | cons j l ih =>
    intro p hp
    rw [hits] at hp
    rw [spread]
    split_ifs at hp ⊢ with hd
    · exact ih Z p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact subset_union_right.trans (subset_spread l _)
      · exact ih _ p hp

/-- The entries that are met are entries of the list. -/
theorem exists_split_of_mem_hits (l : List ι) (Z : Finset Y) :
    ∀ p ∈ hits P l Z, ∃ l₁, l = l₁ ++ p.1 :: p.2 := by
  induction l generalizing Z with
  | nil => intro p hp; simp [hits] at hp
  | cons j l ih =>
    intro p hp
    rw [hits] at hp
    split_ifs at hp
    · obtain ⟨l₁, h⟩ := ih Z p hp
      exact ⟨j :: l₁, by rw [List.cons_append, ← h]⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨[], rfl⟩
      · obtain ⟨l₁, h⟩ := ih _ p hp
        exact ⟨j :: l₁, by rw [List.cons_append, ← h]⟩

variable [Fintype Y] {dist : Y → Y → ℕ} {D : ℕ}

/-- One class of disjoint patches enlarges the set by at most the diameter of the patches. -/
theorem exists_spread_class (hd : IsDist dist) (m l : List ι) {Z Z₁ : Finset Y}
    (hm : m.Pairwise fun i j => Disjoint (P i) (P j)) (hD : ∀ j ∈ m, ∀ x ∈ P j, ∀ y ∈ P j, dist x y ≤ D)
    (h1 : Z₁ ⊆ distNbhd dist Z D) (h2 : ∀ j ∈ m, Disjoint (P j) Z → Disjoint (P j) Z₁) :
    ∃ Z₂ ⊆ distNbhd dist Z D, spread P (m ++ l) Z₁ = spread P l Z₂ ∧
      (hits P (m ++ l) Z₁).length ≤
        (m.filter fun j => ¬ Disjoint (P j) Z).length + (hits P l Z₂).length := by
  induction m generalizing Z₁ with
  | nil => exact ⟨Z₁, h1, rfl, by simp⟩
  | cons j m ih =>
    obtain ⟨hm1, hm2⟩ := List.pairwise_cons.mp hm
    have hD' := fun j' hj' => hD j' (List.mem_cons_of_mem j hj')
    have h2' : ∀ j' ∈ m, Disjoint (P j') Z → Disjoint (P j') Z₁ := fun j' hj' =>
      h2 j' (List.mem_cons_of_mem j hj')
    rw [List.cons_append, spread, hits]
    by_cases hj : Disjoint (P j) Z₁
    · rw [if_pos hj, if_pos hj]
      obtain ⟨Z₂, h3, h4, h5⟩ := ih hm2 hD' h1 h2'
      refine ⟨Z₂, h3, h4, h5.trans (Nat.add_le_add_right ?_ _)⟩
      exact ((List.sublist_cons_self j m).filter _).length_le
    · have hjZ : ¬ Disjoint (P j) Z := fun h => hj (h2 j List.mem_cons_self h)
      rw [if_neg hj, if_neg hj]
      obtain ⟨Z₂, h3, h4, h5⟩ := ih (Z₁ := Z₁ ∪ P j) hm2 hD'
        (union_subset h1 (subset_distNbhd_of_meets hd (r := 0) (hD j List.mem_cons_self)
          (fun h => hjZ (h.mono_right (subset_distNbhd hd Z 0))) |>.trans
            (distNbhd_mono Subset.rfl (by omega))))
        fun j' hj' h => Finset.disjoint_union_right.mpr ⟨h2' j' hj' h, (hm1 j' hj').symm⟩
      refine ⟨Z₂, h3, h4, ?_⟩
      rw [List.length_cons, List.filter_cons_of_pos (by simpa using hjZ), List.length_cons]
      omega

/-- **Classes of disjoint patches.** In a list of classes the set grows by at most `D` in every class, and few
entries are met. -/
theorem spread_flatten_subset (hd : IsDist dist) (cs : List (List ι)) (Z : Finset Y)
    (hcs : ∀ m ∈ cs, m.Pairwise fun i j => Disjoint (P i) (P j))
    (hD : ∀ m ∈ cs, ∀ j ∈ m, ∀ x ∈ P j, ∀ y ∈ P j, dist x y ≤ D) :
    spread P cs.flatten Z ⊆ distNbhd dist Z (cs.length * D) ∧
      (hits P cs.flatten Z).length ≤ cs.length * #(distNbhd dist Z (cs.length * D)) := by
  induction cs generalizing Z with
  | nil => exact ⟨by simpa [spread] using subset_distNbhd hd Z 0, by simp [hits]⟩
  | cons m cs ih =>
    obtain ⟨Z₂, h1, h2, h3⟩ := exists_spread_class hd m cs.flatten (Z := Z) (Z₁ := Z)
      (hcs m List.mem_cons_self) (hD m List.mem_cons_self) (subset_distNbhd hd Z D) fun _ _ h => h
    obtain ⟨h4, h5⟩ := ih Z₂ (fun m' hm' => hcs m' (List.mem_cons_of_mem _ hm'))
      fun m' hm' => hD m' (List.mem_cons_of_mem _ hm')
    have h6 : distNbhd dist Z₂ (cs.length * D) ⊆ distNbhd dist Z ((m :: cs).length * D) :=
      (distNbhd_mono h1 le_rfl).trans ((distNbhd_distNbhd hd Z D _).trans
        (distNbhd_mono Subset.rfl (by rw [List.length_cons]; ring_nf; exact le_rfl)))
    rw [List.flatten_cons]
    refine ⟨h2.trans_subset (h4.trans h6), h3.trans ?_⟩
    have h7 : (m.filter fun j => ¬ Disjoint (P j) Z).length ≤ #Z :=
      length_le_card_of_pairwise_disjoint (S := P) ((hcs m List.mem_cons_self).filter _) fun j hj => by
        simpa using (List.mem_filter.mp hj).2
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact Nat.add_le_add (h5.trans (Nat.mul_le_mul_left _ (card_le_card h6)))
      (h7.trans (card_le_card (subset_distNbhd hd Z _)))

end Hits

section Conj
variable {V ι Y : Type*} [Fintype V] [DecidableEq V] [DecidableEq Y] {q : ℕ} {P : ι → Finset Y}
  {U : ι → List ι → Op V q} {σ : Finset Y → Finset V} {A : Op V q}

/-- The product of the unitary matrices of the entries that are met. -/
def hitProd (P : ι → Finset Y) (U : ι → List ι → Op V q) (l : List ι) (Z : Finset Y) : Op V q :=
  ((hits P l Z).map fun p => U p.1 p.2).prod

/-- **Conjugation of a local operator.** Only the entries that are met one after the other matter. The map `σ`
takes the patches to sets of registers. -/
theorem conj_unitaries (hσ : ∀ {Z Z' : Finset Y}, Disjoint Z Z' → Disjoint (σ Z) (σ Z'))
    (hσm : ∀ {Z Z' : Finset Y}, Z ⊆ Z' → σ Z ⊆ σ Z') (hU : ∀ j l, U j l ∈ unitary (Op V q)) {l : List ι}
    (hs : ∀ l₁ j l₂, l = l₁ ++ j :: l₂ → SupportedOn (σ (P j)) (U j l₂)) {Z : Finset Y}
    (hA : SupportedOn (σ Z) A) :
    (unitaries U l)ᴴ * A * unitaries U l = (hitProd P U l Z)ᴴ * A * hitProd P U l Z ∧
      SupportedOn (σ (spread P l Z)) ((unitaries U l)ᴴ * A * unitaries U l) := by
  induction l generalizing Z A with
  | nil => simpa [unitaries, hitProd, hits, spread] using hA
  | cons j l ih =>
    have hs' : ∀ l₁ j' l₂, l = l₁ ++ j' :: l₂ → SupportedOn (σ (P j')) (U j' l₂) := fun l₁ j' l₂ e =>
      hs (j :: l₁) j' l₂ (by rw [e, List.cons_append])
    have hj := hs [] j l rfl
    have hU1 : (U j l)ᴴ * U j l = 1 := Unitary.star_mul_self_of_mem (hU j l)
    have e : (unitaries U (j :: l))ᴴ * A * unitaries U (j :: l) =
        (unitaries U l)ᴴ * ((U j l)ᴴ * A * U j l) * unitaries U l := by
      rw [unitaries, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e, hitProd, hits, spread]
    by_cases hd : Disjoint (P j) Z
    · have e1 : (U j l)ᴴ * A * U j l = A := by
        rw [Matrix.mul_assoc, ← (hj.commute hA (hσ hd)).eq, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [if_pos hd, if_pos hd, e1]
      exact ih hs' hA
    · rw [if_neg hd, if_neg hd]
      have h1 : SupportedOn (σ (Z ∪ P j)) ((U j l)ᴴ * A * U j l) :=
        ((hj.mono (hσm subset_union_right)).conjTranspose.mul (hA.mono (hσm subset_union_left))).mul
          (hj.mono (hσm subset_union_right))
      obtain ⟨h2, h3⟩ := ih hs' h1
      refine ⟨?_, h3⟩
      rw [h2, List.map_cons, List.prod_cons, conjTranspose_mul, hitProd]
      simp only [Matrix.mul_assoc]

end Conj

/-! ### Sorting into classes -/

section Classes
variable {ι : Type*}

theorem exists_filter_eq_nil (p : ι → Bool) {cs : List (List ι)}
    (h : (cs.flatten.filter p).length < cs.length) :
    ∃ cs₁ m cs₂, cs = cs₁ ++ m :: cs₂ ∧ m.filter p = [] := by
  induction cs with
  | nil => simp at h
  | cons m cs ih =>
    by_cases hm : m.filter p = []
    · exact ⟨[], m, cs, rfl, hm⟩
    · have h1 : 1 ≤ (m.filter p).length := List.length_pos_iff.mpr hm
      rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons] at h
      obtain ⟨cs₁, m', cs₂, h2, h3⟩ := ih (by omega)
      exact ⟨m :: cs₁, m', cs₂, by rw [h2, List.cons_append], h3⟩

/-- **Colours.** If every entry of a list is in conflict with at most `N` later entries, then the list can be
sorted into `N + 1` classes without conflicts. -/
theorem exists_classes (C : ι → ι → Prop) [DecidableRel C] {N : ℕ} (l : List ι)
    (h : ∀ l₁ j l₂, l = l₁ ++ j :: l₂ → (l₂.filter fun i => C j i).length ≤ N) :
    ∃ cs : List (List ι), cs.length = N + 1 ∧ cs.flatten.Perm l ∧
      ∀ m ∈ cs, m.Pairwise fun i j => ¬ C i j := by
  induction l with
  | nil =>
    refine ⟨List.replicate (N + 1) [], List.length_replicate, by simp, fun m hm => ?_⟩
    rw [List.eq_of_mem_replicate hm]; exact List.Pairwise.nil
  | cons j l ih =>
    obtain ⟨cs, h1, h2, h3⟩ := ih fun l₁ j' l₂ e => h (j :: l₁) j' l₂ (by rw [e, List.cons_append])
    have h4 : (cs.flatten.filter fun i => C j i).length < cs.length := by
      rw [(h2.filter _).length_eq, h1]
      exact Nat.lt_succ_of_le (h [] j l rfl)
    obtain ⟨cs₁, m, cs₂, rfl, h5⟩ := exists_filter_eq_nil _ h4
    refine ⟨cs₁ ++ (j :: m) :: cs₂, by simpa using h1, ?_, fun m' hm' => ?_⟩
    · refine List.Perm.trans ?_ (h2.cons j)
      simp only [List.flatten_append, List.flatten_cons, List.cons_append]
      exact List.perm_middle
    · rcases List.mem_append.mp hm' with hm' | hm'
      · exact h3 m' (List.mem_append_left _ hm')
      · rcases List.mem_cons.mp hm' with rfl | hm'
        · refine List.pairwise_cons.mpr ⟨fun i hi => ?_, h3 m (List.mem_append_right _ List.mem_cons_self)⟩
          have h6 := List.filter_eq_nil_iff.mp h5 i hi
          simpa using h6
        · exact h3 m' (List.mem_append_right _ (List.mem_cons_of_mem _ hm'))

end Classes

/-! ### The cost of the boundary, Eq. (59) -/

section Rim
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {I : Finset V} {T T' : List (ℕ × ι)}

/-- The points within the distance `r` of `I` and of its complement. -/
def rim (dist : V → V → ℕ) (I : Finset V) (r : ℕ) : Finset V := distNbhd dist I r ∩ distNbhd dist Iᶜ r

/-- A region that crosses the boundary of `I` lies in the rim. -/
theorem mem_rim_of_crossed {S : Finset V} {r : ℕ} (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r)
    (h : ¬ (Disjoint S I ∨ S ⊆ I)) : ∀ x ∈ S, x ∈ rim dist I r := fun x hx => by
  rw [not_or] at h
  obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp h.2
  exact mem_inter.mpr ⟨mem_distNbhd.mpr ⟨a, ha2, hS a ha1 x hx⟩,
    mem_distNbhd.mpr ⟨b, mem_compl.mpr hb2, hS b hb1 x hx⟩⟩

theorem mem_rim_add (hd : IsDist dist) {x y : V} {r r' : ℕ} (hx : x ∈ rim dist I r) (h : dist x y ≤ r') :
    y ∈ rim dist I (r + r') := by
  obtain ⟨h1, h2⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨distNbhd_distNbhd hd I r r' (mem_distNbhd.mpr ⟨x, h1, h⟩),
    distNbhd_distNbhd hd Iᶜ r r' (mem_distNbhd.mpr ⟨x, h2, h⟩)⟩

theorem rim_mono {r r' : ℕ} (h : r ≤ r') : rim dist I r ⊆ rim dist I r' :=
  inter_subset_inter (distNbhd_mono Subset.rfl h) (distNbhd_mono Subset.rfl h)

/-- **Indices with radii.** The number in front of an index bounds the cones in the list from there on, and
the regions of all indices from there on. -/
structure Tags (dist : V → V → ℕ) (reg : ι → Finset V) (G : ι → Gate V q) (T : List (ℕ × ι)) : Prop where
  cone : ∀ T₁ p T₂, T = T₁ ++ p :: T₂ → ∀ i, reach ((p :: T₂).map fun a => G a.2) {i} ⊆ distBall dist i p.1
  supp : ∀ a ∈ T, (G a.2).supp ⊆ reg a.2
  diam : ∀ a ∈ T, ∀ x ∈ reg a.2, ∀ y ∈ reg a.2, dist x y ≤ a.1
  sorted : T.Pairwise fun a b => b.1 ≤ a.1

theorem Tags.sublist (h : Tags dist reg G T) (hT : T'.Sublist T) : Tags dist reg G T' := by
  refine ⟨fun T₁ p T₂ e i => ?_, fun a ha => h.supp a (hT.subset ha), fun a ha => h.diam a (hT.subset ha),
    h.sorted.sublist hT⟩
  have h1 : (p :: T₂).Sublist T := (e ▸ List.sublist_append_right T₁ (p :: T₂)).trans hT
  obtain ⟨r₁, r₂, rfl, h2, h3⟩ := List.cons_sublist_iff.mp h1
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h2
  refine (reach_mono (l := (p :: (t ++ r₂)).map fun a => G a.2) ?_ Subset.rfl).trans
    (h.cone s p (t ++ r₂) (by simp) i)
  exact ((h3.trans (List.sublist_append_right t r₂)).cons_cons p).map _

/-- A gate counts if it acts near the boundary. -/
def rimCost (dist : V → V → ℕ) (G : ι → Gate V q) (I : Finset V) (a : ℕ × ι) : ℝ :=
  if Disjoint (G a.2).supp (rim dist I (2 * a.1)) then 0 else 4 * (G a.2).cost

theorem rimCost_nonneg (a : ℕ × ι) : 0 ≤ rimCost dist G I a := by
  have := (G a.2).cost_nonneg
  unfold rimCost; split_ifs <;> positivity

/-- A gate without support is a number. -/
theorem norm_mul_norm_le_one_of_supp_eq {g : Gate V q} (h : g.supp = ∅) : ‖g.op‖ * ‖g.inv‖ ≤ 1 := by
  obtain ⟨a, h1⟩ : ∃ a : ℂ, g.op = a • (1 : Op V q) :=
    ⟨_, (h ▸ g.supp_op : SupportedOn ∅ g.op).eq_smul_one⟩
  obtain ⟨b, h2⟩ : ∃ b : ℂ, g.inv = b • (1 : Op V q) :=
    ⟨_, (h ▸ g.supp_inv : SupportedOn ∅ g.inv).eq_smul_one⟩
  have h3 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
  have h4 := g.op_inv
  rw [h1, h2, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h4
  have h5 : ‖a‖ * ‖b‖ * ‖(1 : Op V q)‖ = ‖(1 : Op V q)‖ := by
    rw [← norm_mul, ← norm_smul, h4]
  calc ‖g.op‖ * ‖g.inv‖ = ‖a‖ * ‖b‖ * ‖(1 : Op V q)‖ * ‖(1 : Op V q)‖ := by
        rw [h1, h2, norm_smul, norm_smul]; ring
    _ = ‖(1 : Op V q)‖ * ‖(1 : Op V q)‖ := by rw [h5]
    _ ≤ 1 := by nlinarith [norm_nonneg (1 : Op V q)]

/-- The condition number after a conjugation with a gate. -/
theorem cond_conj_le {g : Gate V q} {E : Op V q} (hE : E⁻¹ * E = 1) {c x : ℝ} (hg : g.CostLE c)
    (h : ‖E‖ * ‖E⁻¹‖ ≤ Real.exp x) :
    ‖g.op * E * g.inv‖ * ‖(g.op * E * g.inv)⁻¹‖ ≤ Real.exp (4 * c) * Real.exp x := by
  have h2 : (g.op * E * g.inv)⁻¹ = g.op * E⁻¹ * g.inv := by
    refine Matrix.inv_eq_left_inv ?_
    calc g.op * E⁻¹ * g.inv * (g.op * E * g.inv) = g.op * (E⁻¹ * (g.inv * g.op) * E) * g.inv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g.inv_op, Matrix.mul_one, hE, Matrix.mul_one, g.op_inv]
  have h3 : ∀ B : Op V q, ‖g.op * B * g.inv‖ ≤ Real.exp (2 * c) * ‖B‖ := fun B => by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
    calc ‖g.op‖ * ‖B‖ * ‖g.inv‖ = (‖g.op‖ * ‖g.inv‖) * ‖B‖ := by ring
      _ ≤ _ := by
        rw [two_mul, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hg.1 hg.2 (norm_nonneg _) (Real.exp_pos _).le)
          (norm_nonneg _)
  rw [h2]
  calc _ ≤ (Real.exp (2 * c) * ‖E‖) * (Real.exp (2 * c) * ‖E⁻¹‖) :=
        mul_le_mul (h3 _) (h3 _) (norm_nonneg _) (by positivity)
    _ = Real.exp (4 * c) * (‖E‖ * ‖E⁻¹‖) := by
        rw [show 4 * c = 2 * c + 2 * c by ring, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The condition number after a multiplication with a gate. -/
theorem cond_mul_le {g : Gate V q} {E : Op V q} (hE : E⁻¹ * E = 1) {y x : ℝ}
    (hg : ‖g.op‖ * ‖g.inv‖ ≤ Real.exp y) (h : ‖E‖ * ‖E⁻¹‖ ≤ Real.exp x) :
    ‖g.op * E‖ * ‖(g.op * E)⁻¹‖ ≤ Real.exp y * Real.exp x := by
  have h2 : (g.op * E)⁻¹ = E⁻¹ * g.inv := by
    refine Matrix.inv_eq_left_inv ?_
    calc E⁻¹ * g.inv * (g.op * E) = E⁻¹ * (g.inv * g.op) * E := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [g.inv_op, Matrix.mul_one, hE]
  rw [h2]
  calc _ ≤ (‖g.op‖ * ‖E‖) * (‖E⁻¹‖ * ‖g.inv‖) :=
        mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _) (by positivity)
    _ = (‖g.op‖ * ‖g.inv‖) * (‖E‖ * ‖E⁻¹‖) := by ring
    _ ≤ _ := mul_le_mul hg h (by positivity) (Real.exp_pos _).le

/-- **The condition number of the edge** is bounded by the costs of the gates near the boundary. -/
theorem cond_edgeOn_le (hd : IsDist dist) (I : Finset V) (h : Tags dist reg G T) :
    ‖edgeOn reg G I (T.map Prod.snd)‖ * ‖(edgeOn reg G I (T.map Prod.snd))⁻¹‖ ≤
      Real.exp ((T.map (rimCost dist G I)).sum) := by
  have hinv : ∀ l : List ι, (edgeOn reg G I l)⁻¹ * edgeOn reg G I l = 1 ∧
      edgeOn reg G I l * (edgeOn reg G I l)⁻¹ = 1 := fun l => by
    have h1 := edgeOn_mul_inv (reg := reg) (G := G) (I := I) (l := l)
    rw [Matrix.inv_eq_left_inv h1.2]; exact ⟨h1.2, h1.1⟩
  induction T with
  | nil =>
    have e : edgeOn reg G I [] = 1 := by simp [edgeOn, uncrossed]
    have h3 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
    rw [List.map_nil, e, inv_one, List.map_nil, List.sum_nil, Real.exp_zero]
    nlinarith [norm_nonneg (1 : Op V q)]
  | cons p T ih =>
    have ih := ih (h.sublist (List.sublist_cons_self p T))
    obtain ⟨ρ, j⟩ := p
    have hcone := h.cone [] (ρ, j) T rfl
    have hreg : ∀ a ∈ (ρ, j) :: T, ∀ x ∈ reg a.2, ∀ y ∈ reg a.2, dist x y ≤ ρ := fun a ha x hx y hy => by
      refine (h.diam a ha x hx y hy).trans ?_
      rcases List.mem_cons.mp ha with rfl | ha
      exacts [le_rfl, (List.pairwise_cons.mp h.sorted).1 a ha]
    rw [List.map_cons, List.map_cons, List.sum_cons, Real.exp_add]
    set l := T.map Prod.snd with hl
    obtain ⟨hE1, hE2⟩ := hinv l
    set E := edgeOn reg G I l with hE
    have hs : ∀ j' ∈ l, (G j').supp ⊆ reg j' := fun j' hj' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj'
      exact h.supp a (List.mem_cons_of_mem _ ha)
    obtain ⟨Z, hZ1, hZ2⟩ := exists_supportedOn_edgeOn (I := I) hs
    have hcost := (G j).costLE_cost
    have hc0 := (G j).cost_nonneg
    -- the edge lies in the rim
    have hZ : ∀ y ∈ Z, y ∈ rim dist I (2 * ρ) := fun y hy => by
      obtain ⟨i, h1, j', hj', h2, h3⟩ := hZ2 y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj'
      have h4 := mem_rim_of_crossed (hreg a (List.mem_cons_of_mem _ ha)) h3 i h2
      have h5 : y ∈ reach (((ρ, j) :: T).map fun a => G a.2) {i} := by
        rw [List.map_cons]
        refine reach_subset_cons _ _ _ ?_
        have e : T.map (fun a => G a.2) = l.map G := by rw [hl, List.map_map]; rfl
        rwa [e]
      rw [two_mul]
      exact mem_rim_add hd h4 (mem_distBall.mp (hcone i h5))
    by_cases hx : Disjoint (reg j) I ∨ reg j ⊆ I
    · rw [edgeOn_cons_of_uncrossed hx, ← hE]
      by_cases hdis : Disjoint (G j).supp Z
      · rw [gate_conj_of_disjoint hZ1 hdis]
        exact ih.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (rimCost_nonneg _)))
      · have h1 : rimCost dist G I (ρ, j) = 4 * (G j).cost := if_neg fun h2 => hdis (h2.mono_right hZ)
        rw [h1]
        exact cond_conj_le hE1 hcost ih
    · rw [edgeOn_cons_of_crossed hx, ← hE]
      refine cond_mul_le hE1 ?_ ih
      rcases (G j).supp.eq_empty_or_nonempty with h5 | ⟨y, hy⟩
      · exact (norm_mul_norm_le_one_of_supp_eq h5).trans (Real.one_le_exp (rimCost_nonneg _))
      · have h6 : rimCost dist G I (ρ, j) = 4 * (G j).cost := by
          refine if_neg fun h7 => Finset.disjoint_left.mp h7 hy ?_
          exact rim_mono (by omega) (mem_rim_of_crossed (hreg _ List.mem_cons_self) hx y
            (h.supp _ List.mem_cons_self hy))
        rw [h6, show 4 * (G j).cost = (G j).cost + (G j).cost + 2 * (G j).cost by ring, Real.exp_add]
        refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by linarith)))
        rw [Real.exp_add]
        exact mul_le_mul hcost.1 hcost.2 (norm_nonneg _) (Real.exp_pos _).le

/-- The costs of one layer: at most as many gates count as there are points in the rim. -/
theorem sum_rimCost_layer_le {m : List ι} (hm : DisjointLayer (m.map G)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j ∈ m, (G j).cost ≤ b) (I : Finset V) (ρ : ℕ) :
    ((m.map fun j => (ρ, j)).map (rimCost dist G I)).sum ≤ #(rim dist I (2 * ρ)) * (4 * b) := by
  set F := m.filter fun j => ¬ Disjoint (G j).supp (rim dist I (2 * ρ)) with hF
  have e : ∀ m : List ι, ((m.map fun j => (ρ, j)).map (rimCost dist G I)).sum =
      ((m.filter fun j => ¬ Disjoint (G j).supp (rim dist I (2 * ρ))).map fun j => 4 * (G j).cost).sum :=
    fun m => by
      induction m with
      | nil => rfl
      | cons j m ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.filter_cons]
        by_cases hj : Disjoint (G j).supp (rim dist I (2 * ρ)) <;> simp [rimCost, hj]
  have h1 : F.length ≤ #(rim dist I (2 * ρ)) :=
    length_le_card_of_pairwise_disjoint (S := fun j => (G j).supp)
      ((List.pairwise_map.mp hm).filter _) fun j hj => by simpa using (List.mem_filter.mp hj).2
  have h2 := List.sum_le_card_nsmul (F.map fun j => 4 * (G j).cost) (4 * b) fun s hs => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have := h j (List.mem_filter.mp hj).1
    linarith
  rw [List.length_map, nsmul_eq_mul] at h2
  rw [e]
  exact h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity))

end Rim

/-! ### The rim of a ball on the torus -/

section Torus
variable {L : ℕ} [NeZero L]

theorem card_cyc_eq_le (i : ℕ) : #{a : ZMod L | cyc a = i} ≤ 2 := by
  refine (card_le_card (t := {((i : ℤ) : ZMod L), ((-(i : ℤ) : ℤ) : ZMod L)}) fun a ha => ?_).trans
    card_le_two
  have h1 : a.valMinAbs.natAbs = i := (mem_filter.mp ha).2
  have h2 : ((a.valMinAbs : ℤ) : ZMod L) = a := ZMod.coe_valMinAbs a
  rcases Int.natAbs_eq a.valMinAbs with h3 | h3
  · rw [h1] at h3; rw [h3] at h2; exact mem_insert.mpr (Or.inl h2.symm)
  · rw [h1] at h3; rw [h3] at h2; exact mem_insert_of_mem (mem_singleton.mpr h2.symm)

/-- A sphere of radius `t` has at most `4 (t + 1)` sites. -/
theorem card_sphere_le (x : Site L) (t : ℕ) : #{y | Site.dist x y = t} ≤ 4 * (t + 1) := by
  have h1 : ({y | Site.dist x y = t} : Finset (Site L)) ⊆ (range (t + 1)).biUnion fun i =>
      (({a : ZMod L | cyc a = i} : Finset (ZMod L)) ×ˢ ({b : ZMod L | cyc b = t - i} : Finset (ZMod L))).image
        fun p => (x.1 - p.1, x.2 - p.2) := fun y hy => by
    have h2 : cyc (x.1 - y.1) + cyc (x.2 - y.2) = t := (mem_filter.mp hy).2
    refine mem_biUnion.mpr ⟨cyc (x.1 - y.1), mem_range.mpr (by omega), mem_image.mpr
      ⟨(x.1 - y.1, x.2 - y.2), mem_product.mpr ⟨by simp, ?_⟩, by simp⟩⟩
    rw [mem_filter]; exact ⟨mem_univ _, by dsimp only; omega⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 4 fun i _ => ?_).trans_eq (by rw [card_range, smul_eq_mul, mul_comm])
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (card_cyc_eq_le i) (card_cyc_eq_le (t - i))

/-- The registers at the sites within the distance `r` of a set of sites. -/
def siteBall {V : Type*} [Fintype V] [DecidableEq V] (pos : V → Site L) (C : Finset (Site L)) (r : ℕ) :
    Finset V :=
  spinsAt pos (nbhd C r)

theorem mem_siteBall {V : Type*} [Fintype V] [DecidableEq V] {pos : V → Site L} {C : Finset (Site L)}
    {r : ℕ} {v : V} : v ∈ siteBall pos C r ↔ ∃ x ∈ C, Site.dist x (pos v) ≤ r := by
  rw [siteBall, mem_spinsAt, mem_nbhd]

/-- **The rim of a ball** has a number of points proportional to its radius. -/
theorem card_rim_siteBall_le {V : Type*} [Fintype V] [DecidableEq V] {pos : V → Site L} {N₀ : ℕ}
    (hpos : ∀ x, #{v | pos v = x} ≤ N₀) (x : Site L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ρ : ℕ) :
    #(rim (posDist pos) (siteBall pos {x} ℓ) (2 * ρ)) ≤ 32 * N₀ * (1 + ρ) ^ 2 * ℓ := by
  have h1 : #(rim (posDist pos) (siteBall pos {x} ℓ) (2 * ρ)) ≤
      N₀ * #((Ico (ℓ + 1 - 2 * ρ) (ℓ + 2 * ρ + 1)).biUnion fun t =>
        ({y | Site.dist x y = t} : Finset (Site L))) := by
    refine card_le_mul_card_image_of_maps_to (f := pos) (fun v hv => ?_) N₀ fun y _ =>
      (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩).trans (hpos y)
    obtain ⟨h2, h3⟩ := mem_inter.mp hv
    obtain ⟨a, ha1, ha2⟩ := mem_distNbhd.mp h2
    obtain ⟨b, hb1, hb2⟩ := mem_distNbhd.mp h3
    obtain ⟨x', hx', ha3⟩ := mem_siteBall.mp ha1
    rw [mem_singleton] at hx'
    subst hx'
    have hb3 : ¬ Site.dist x' (pos b) ≤ ℓ := fun h =>
      mem_compl.mp hb1 (mem_siteBall.mpr ⟨x', mem_singleton_self x', h⟩)
    have h4 := Site.dist_triangle x' (pos a) (pos v)
    have h5 := Site.dist_triangle x' (pos v) (pos b)
    rw [posDist] at ha2 hb2
    rw [Site.dist_comm] at hb2
    exact mem_biUnion.mpr ⟨Site.dist x' (pos v), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
  have h2 : #((Ico (ℓ + 1 - 2 * ρ) (ℓ + 2 * ρ + 1)).biUnion fun t =>
      ({y | Site.dist x y = t} : Finset (Site L))) ≤
      4 * ρ * (4 * (ℓ + 2 * ρ + 1)) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * (ℓ + 2 * ρ + 1)) fun t ht => ?_).trans ?_)
    · have := (mem_Ico.mp ht).2
      exact (card_sphere_le x t).trans (by omega)
    · rw [Nat.card_Ico, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  refine (h1.trans (Nat.mul_le_mul_left _ h2)).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  nlinarith [Nat.zero_le (N₀ * ρ * ρ * m), Nat.zero_le (N₀ * ρ * m), Nat.zero_le (N₀ * m),
    Nat.zero_le (N₀ * ρ), Nat.zero_le N₀, Nat.zero_le (N₀ * ρ * ρ)]

end Torus

/-! ### The boundary cost for the list of a branch -/

section Branch
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {K M k s R : ℕ} {c η : ℝ} {Ts : List (ℕ × List ι)} {Bs : List (List ι)}

/-- All indices of a branch with the radii of the cones: `k R` in the first layers, and `k R + K M r` for a
correction of the length `r`. -/
def branchTags (K M k R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) : List (ℕ × ι) :=
  (Ts.map fun p => p.2.map fun j => (k * R + K * M * p.1, j)).flatten ++
    (Bs.map fun l => l.map fun j => (k * R, j)).flatten

theorem map_snd_branchTags (K M k R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) :
    (branchTags K M k R Ts Bs).map Prod.snd = allOf (branchLayers K R Ts Bs) := by
  have h : ∀ (r : ℕ) (l : List ι), (l.map fun j => (r, j)).map Prod.snd = l := fun r l => by
    rw [List.map_map]; exact List.map_id _
  rw [allOf_branchLayers, branchTags, List.map_append, List.map_flatten, List.map_flatten, List.map_map,
    List.map_map]
  congr 2
  · exact List.map_congr_left fun p _ => h _ _
  · exact (List.map_congr_left fun l _ => h _ l).trans (List.map_id _)

theorem map_gate_branchTags (G : ι → Gate V q) (K M k R : ℕ) (Ts : List (ℕ × List ι)) (Bs : List (List ι)) :
    (branchTags K M k R Ts Bs).map (fun a => (a.1, G a.2)) =
      tagged K M (k * R) (Ts.map fun p => (p.1, p.2.map G)) ++
        tag (k * R) (Bs.map fun l => l.map G).flatten := by
  rw [branchTags, List.map_append, tagged, List.map_flatten, List.map_flatten, List.map_map, List.map_map,
    List.map_map, tag, List.map_flatten, List.map_map]
  congr 2
  · refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, tag, List.map_map]
    rfl
  · refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, List.map_map]
    rfl

theorem mem_branchTags {a : ℕ × ι} (h : a ∈ branchTags K M k R Ts Bs) :
    (∃ p ∈ Ts, a.2 ∈ p.2 ∧ a.1 = k * R + K * M * p.1) ∨ ∃ l ∈ Bs, a.2 ∈ l ∧ a.1 = k * R := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, h1⟩ := List.mem_flatten.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
    exact Or.inl ⟨p, hp, hj, rfl⟩
  · obtain ⟨l, hl, h1⟩ := List.mem_flatten.mp h
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
    exact Or.inr ⟨l', hl', hj, rfl⟩

theorem sorted_branchTags (h : Ts.Pairwise fun p p' => p'.1 ≤ p.1) :
    (branchTags K M k R Ts Bs).Pairwise fun a b => b.1 ≤ a.1 := by
  have h1 : ∀ (r : ℕ) (l : List ι), (l.map fun j => (r, j)).Pairwise fun a b => b.1 ≤ a.1 := fun r l =>
    List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
  refine List.pairwise_append.mpr ⟨?_, ?_, fun a ha b hb => ?_⟩
  · refine List.pairwise_flatten.mpr ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl; exact h1 _ _
    · refine List.pairwise_map.mpr (h.imp fun {p p'} hp a ha b hb => ?_)
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hb
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _
  · refine List.pairwise_flatten.mpr ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl; exact h1 _ _
    · refine List.pairwise_map.mpr (List.pairwise_of_forall fun p p' a ha b hb => ?_)
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp hb
      exact le_rfl
  · obtain ⟨l, hl, h2⟩ := List.mem_flatten.mp ha
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h2
    obtain ⟨l', hl', h3⟩ := List.mem_flatten.mp hb
    obtain ⟨p', -, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp h3
    exact Nat.le_add_right _ _

/-- **The radii of a branch.** -/
theorem tags_branchTags (hd : IsDist dist)
    (h : BranchList dist K M k s R c η (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G))
    (hT : ∀ p ∈ Ts, ∀ i ∈ p.2, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, dist x y ≤ K * p.1)
    (hB : ∀ l ∈ Bs, ∀ i ∈ l, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, dist x y ≤ R) :
    Tags dist reg G (branchTags K M k R Ts Bs) := by
  have hsort : Ts.Pairwise fun p p' => p'.1 ≤ p.1 := by
    have h1 := h.corrections.sorted
    rw [List.pairwise_map] at h1; exact h1
  refine ⟨fun T₁ p T₂ e i => ?_, fun a ha => ?_, fun a ha x hx y hy => ?_, sorted_branchTags hsort⟩
  · have hbase : ∀ i, reach (Bs.map fun l => l.map G).flatten {i} ⊆ distBall dist i (k * R) := fun i =>
      (reach_base_subset hd h.disjoint h.diam i).trans (distBall_mono (Nat.mul_le_mul_right R h.length_le))
    have h1 : Radii dist (tag (k * R) (Bs.map fun l => l.map G).flatten) := by
      have h2 := radii_tag_append (dist := dist) (m := (Bs.map fun l => l.map G).flatten)
        (l := ([] : List (ℕ × Gate V q))) (r := k * R) trivial fun i => by
          rw [List.map_nil, List.append_nil]; exact hbase i
      rwa [List.append_nil] at h2
    have h3 := radii_tagged hd h1 (ρ := k * R) (fun i => by rw [map_snd_tag]; exact hbase i) h.corrections
    rw [← map_gate_branchTags, e, List.map_append, List.map_cons] at h3
    have h4 := h3.split _ _ _ rfl i
    refine (subset_of_eq ?_).trans h4
    rw [← List.map_cons (f := fun a : ℕ × ι => (a.1, G a.2)), List.map_map]
    rfl
  · rcases mem_branchTags ha with ⟨p, hp, h1, -⟩ | ⟨l, hl, h1, -⟩
    exacts [(hT p hp _ h1).1, (hB l hl _ h1).1]
  · rcases mem_branchTags ha with ⟨p, hp, h1, h2⟩ | ⟨l, hl, h1, h2⟩
    · refine ((hT p hp _ h1).2 x hx y hy).trans ?_
      have h3 := h.corrections.le_len _ (List.mem_map_of_mem hp)
      dsimp only at h3
      have h4 : p.1 ≤ M * p.1 := by
        refine le_trans ?_ (h.corrections.sum_len p.1 h3)
        refine List.le_sum_of_mem (List.mem_filter.mpr ⟨?_, by simp⟩)
        rw [List.map_map]
        exact List.mem_map_of_mem (f := Prod.fst ∘ fun p : ℕ × List ι => (p.1, p.2.map G)) hp
      have h5 : K * p.1 ≤ K * M * p.1 := by rw [mul_assoc]; exact Nat.mul_le_mul_left K h4
      omega
    · refine ((hB l hl _ h1).2 x hx y hy).trans ?_
      have h3 : 1 ≤ k := le_trans (by
        rw [List.length_map]; exact List.length_pos_of_mem hl) h.length_le
      rw [h2]; exact Nat.le_mul_of_pos_left R h3

/-- The costs of all gates of a branch near the boundary of `I`. -/
theorem exists_sum_rimCost_le (hs : 1 ≤ s) (hη : 0 ≤ η)
    (h : BranchList dist K M k s R c η (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G))
    (I : Finset V) : ∃ N, ((branchTags K M k R Ts Bs).map (rimCost dist G I)).sum ≤
      k * (#(rim dist I (2 * (k * R))) * (4 * η)) + M * ∑ r ∈ Ico s N,
        #(rim dist I (2 * (k * R + K * M * r))) * (4 * Real.exp (-(c * (r * Real.log r)))) := by
  set F : ℕ → ℝ := fun r => #(rim dist I (2 * (k * R + K * M * r))) * (4 * Real.exp (-(c * (r * Real.log r))))
    with hF
  obtain ⟨N, -, hN⟩ := LocalProjection.exists_radius_bound id (Ts.map Prod.fst) s
  refine ⟨N, ?_⟩
  rw [branchTags, List.map_append, List.sum_append, add_comm]
  refine add_le_add ?_ ?_
  · have h1 : ∀ Bs' : List (List ι), (∀ l ∈ Bs', l ∈ Bs) →
        (((Bs'.map fun l => l.map fun j => (k * R, j)).flatten).map (rimCost dist G I)).sum ≤
          Bs'.length * (#(rim dist I (2 * (k * R))) * (4 * η)) := fun Bs' => by
      induction Bs' with
      | nil => intro _; simp
      | cons l Bs' ih =>
        intro h2
        have h3 := h2 l List.mem_cons_self
        have h4 := ih fun l' hl' => h2 l' (List.mem_cons_of_mem _ hl')
        have h5 := sum_rimCost_layer_le (dist := dist) (h.disjoint _ (List.mem_map_of_mem h3)) hη (fun j hj =>
          (h.gates _ (List.mem_map_of_mem h3) (G j) (List.mem_map_of_mem hj)).elim
            (fun h => by rw [h.cost_eq]; exact hη) fun h => (G j).cost_le_size.trans h) I (k * R)
        rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.length_cons]
        push_cast
        linarith
    refine (h1 Bs fun _ h => h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 := h.length_le
    rw [List.length_map] at h2
    exact_mod_cast h2
  · have h1 : ∀ Ts' : List (ℕ × List ι), (∀ p ∈ Ts', p ∈ Ts) →
        (((Ts'.map fun p => p.2.map fun j => (k * R + K * M * p.1, j)).flatten).map (rimCost dist G I)).sum ≤
          ((Ts'.map Prod.fst).map F).sum := fun Ts' => by
      induction Ts' with
      | nil => intro _; simp
      | cons p Ts' ih =>
        intro h2
        have h3 := List.mem_map_of_mem (f := fun p : ℕ × List ι => (p.1, p.2.map G)) (h2 p List.mem_cons_self)
        have h5 := sum_rimCost_layer_le (dist := dist) (h.corrections.disjoint _ h3) (Real.exp_pos _).le
          (fun j hj => (G j).cost_le_size.trans (h.weak _ h3 (G j) (List.mem_map_of_mem hj))) I
          (k * R + K * M * p.1)
        rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.map_cons,
          List.sum_cons]
        exact add_le_add h5 (ih fun p' hp' => h2 p' (List.mem_cons_of_mem _ hp'))
    have h2 : (Ts.map fun p => (p.1, p.2.map G)).map Prod.fst = Ts.map Prod.fst := by rw [List.map_map]; rfl
    refine (h1 Ts fun _ h => h).trans (sum_map_le_of_count (fun r => by positivity)
      (fun r hr => ⟨?_, hN r hr⟩) fun r hr => ?_)
    · rw [← h2] at hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact h.corrections.le_len p hp
    · rw [← h2] at hr ⊢
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have h3 := h.corrections.le_len p hp
      exact LocalProjection.count_len_le (hs.trans h3) (h.corrections.sum_len p.1 h3)

end Branch

/-- The constant of Eq. (59), for `N₀` registers at a site. -/
def edgeCost (N₀ K M k s R : ℕ) (c η : ℝ) : ℝ :=
  128 * N₀ * (1 + k * R + K * M) ^ 2 * (k * η + M * Real.exp (-(c / 2 * (s * Real.log s))))

theorem edgeCost_nonneg {N₀ K M k s R : ℕ} {c η : ℝ} (hη : 0 ≤ η) : 0 ≤ edgeCost N₀ K M k s R c η := by
  unfold edgeCost; positivity

/-- **Eq. (59), the cost of the boundary.** The registers have positions on the torus, with at most `N₀` at
every site. For every part of the list of a branch, the gates that cross the boundary of a ball of radius `ℓ`
cost at most a constant times `ℓ`. The constant is small if the first changes and the shortest corrections are
small. -/
theorem exists_edge_le {c : ℝ} (hc : 0 < c) : ∃ s₀ : ℕ, 1 ≤ s₀ ∧
    ∀ {V ι : Type*} [Fintype V] [DecidableEq V] {L q : ℕ} [NeZero L] {pos : V → Site L} {reg : ι → Finset V}
      {G : ι → Gate V q} {K M k N₀ s R : ℕ} {η : ℝ} {Ts : List (ℕ × List ι)} {Bs : List (List ι)},
      (∀ x, #{v | pos v = x} ≤ N₀) → s₀ ≤ s → 0 ≤ η →
      BranchList (posDist pos) K M k s R c η (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G) →
      (∀ p ∈ Ts, ∀ i ∈ p.2, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, posDist pos x y ≤ K * p.1) →
      (∀ l ∈ Bs, ∀ i ∈ l, (G i).supp ⊆ reg i ∧ ∀ x ∈ reg i, ∀ y ∈ reg i, posDist pos x y ≤ R) →
      ∀ {l : List ι}, l.Sublist (allOf (branchLayers K R Ts Bs)) →
        ∀ (C : Finset (Site L)), #C ≤ 1 → ∀ ℓ, 1 ≤ ℓ →
        ‖edgeOn reg G (siteBall pos C ℓ) l‖ * ‖(edgeOn reg G (siteBall pos C ℓ) l)⁻¹‖ ≤
          Real.exp (edgeCost N₀ K M k s R c η * ℓ) := by
  obtain ⟨s₀, h1, h2⟩ := exists_tail_le 1 hc
  refine ⟨s₀, h1, fun {V ι} _ _ {L q} _ {pos reg G K M k N₀ s R η Ts Bs} hpos hs hη h hT hB l hl C hC ℓ
    hℓ => ?_⟩
  have hs1 := h1.trans hs
  have hdist := isDist_posDist pos
  have htags := tags_branchTags hdist h hT hB
  rw [← map_snd_branchTags K M k R] at hl
  obtain ⟨T, hT', rfl⟩ := List.sublist_map_iff.mp hl
  refine (cond_edgeOn_le hdist (siteBall pos C ℓ) (htags.sublist hT')).trans (Real.exp_le_exp.mpr ?_)
  have h3 : (T.map (rimCost (posDist pos) G (siteBall pos C ℓ))).sum ≤
      ((branchTags K M k R Ts Bs).map (rimCost (posDist pos) G (siteBall pos C ℓ))).sum :=
    List.Sublist.sum_le_sum (hT'.map _) fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; exact rimCost_nonneg b
  refine h3.trans ?_
  obtain ⟨N, h4⟩ := exists_sum_rimCost_le (dist := posDist pos) hs1 hη h (siteBall pos C ℓ)
  refine h4.trans ?_
  have hrim : ∀ ρ : ℕ, (#(rim (posDist pos) (siteBall pos C ℓ) (2 * ρ)) : ℝ) ≤ 32 * N₀ * (1 + ρ) ^ 2 * ℓ :=
    fun ρ => by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · have e : rim (posDist pos) (siteBall pos ∅ ℓ) (2 * ρ) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨a, ha, -⟩ := mem_distNbhd.mp (mem_inter.mp hv).1
          obtain ⟨x, hx, -⟩ := mem_siteBall.mp ha
          exact absurd hx (notMem_empty x)
        rw [e, card_empty, Nat.cast_zero]; positivity
      · obtain ⟨x, rfl⟩ := card_eq_one.mp (le_antisymm hC hne.card_pos)
        exact_mod_cast card_rim_siteBall_le hpos x hℓ ρ
  set Θ : ℝ := (1 + k * R + K * M) ^ 2 with hΘ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hKM : (0 : ℝ) ≤ K * M := by positivity
  have hkR : (0 : ℝ) ≤ k * R := by positivity
  have hbase : (#(rim (posDist pos) (siteBall pos C ℓ) (2 * (k * R))) : ℝ) ≤ 32 * N₀ * Θ * ℓ := by
    refine (hrim (k * R)).trans ?_
    push_cast
    have h5 : (1 + (k : ℝ) * R) ^ 2 ≤ Θ := pow_le_pow_left₀ (by positivity) (by linarith) 2
    gcongr
  have hcorr : ∀ r : ℕ, (#(rim (posDist pos) (siteBall pos C ℓ) (2 * (k * R + K * M * r))) : ℝ) *
      (4 * Real.exp (-(c * (r * Real.log r)))) ≤ 128 * N₀ * Θ * ℓ *
        ((1 + r : ℝ) ^ (3 * 1) * Real.exp (r - c * (r * Real.log r))) := fun r => by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h5 : (1 + ((k * R + K * M * r : ℕ) : ℝ)) ^ 2 ≤ Θ * (1 + r) ^ 2 := by
      rw [hΘ, ← mul_pow]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith [mul_nonneg hkR hr0]
    have h6 : (1 + (r : ℝ)) ^ 2 ≤ (1 + r) ^ (3 * 1) := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h7 : Real.exp (-(c * (r * Real.log r))) ≤ Real.exp (r - c * (r * Real.log r)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc _ ≤ (32 * N₀ * (Θ * (1 + r) ^ 2) * ℓ) * (4 * Real.exp (-(c * (r * Real.log r)))) := by
          refine mul_le_mul_of_nonneg_right ((hrim _).trans ?_) (by positivity)
          gcongr
      _ = 128 * N₀ * Θ * ℓ * ((1 + r) ^ 2 * Real.exp (-(c * (r * Real.log r)))) := by ring
      _ ≤ _ := by gcongr
  have hsum : ∑ r ∈ Ico s N, (#(rim (posDist pos) (siteBall pos C ℓ) (2 * (k * R + K * M * r))) : ℝ) *
      (4 * Real.exp (-(c * (r * Real.log r)))) ≤
        128 * N₀ * Θ * ℓ * Real.exp (-(c / 2 * (s * Real.log s))) := by
    refine (sum_le_sum fun r _ => hcorr r).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h2 s hs N) (by positivity)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc _ ≤ k * (32 * N₀ * Θ * ℓ * (4 * η)) +
          M * (128 * N₀ * Θ * ℓ * Real.exp (-(c / 2 * (s * Real.log s)))) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase (by positivity)) hk0)
          (mul_le_mul_of_nonneg_left hsum hM0)
    _ = _ := by rw [edgeCost]; ring

/-! ### Lemma 9 on the torus -/

section TorusGate
variable {L : ℕ} [NeZero L] {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {pos : V → Site L}
  {sites : ι → Finset (Site L)} {G : ι → Gate V q} {ρ ℓ : ℕ} {l : List ι} {w : Word V q} {g : Gate V q}
  {S : Finset (Site L)}

omit [NeZero L] in
/-- One site of a set of sites, or none if the set is empty. -/
def core (S : Finset (Site L)) : Finset (Site L) := if h : S.Nonempty then {h.choose} else ∅

omit [NeZero L] in
theorem card_core_le (S : Finset (Site L)) : #(core S) ≤ 1 := by
  unfold core; split_ifs <;> simp

omit [NeZero L] in
theorem core_subset (S : Finset (Site L)) : core S ⊆ S := by
  unfold core
  split_ifs with h
  · exact singleton_subset_iff.mpr h.choose_spec
  · exact empty_subset S

omit [NeZero L] in
theorem core_eq_of_mem {x : Site L} (hx : x ∈ S) : ∃ z ∈ S, core S = {z} := by
  have h : S.Nonempty := ⟨x, hx⟩
  exact ⟨h.choose, h.choose_spec, by rw [core, dif_pos h]⟩

/-- **A list of gates on the torus.** The gate `G j` acts on registers at the sites `sites j`. The number `ρ`
bounds the diameters of these sets and the cones in the list. -/
structure TorusList (pos : V → Site L) (sites : ι → Finset (Site L)) (G : ι → Gate V q) (ρ : ℕ) (l : List ι) :
    Prop where
  supp : ∀ j ∈ l, (G j).supp ⊆ spinsAt pos (sites j)
  diam : ∀ j ∈ l, DiamLE (sites j) ρ
  cone : ∀ i, reach (l.map G) {i} ⊆ distBall (posDist pos) i ρ

omit [NeZero L] in
theorem TorusList.sublist {l' : List ι} (h : TorusList pos sites G ρ l) (hl : l'.Sublist l) :
    TorusList pos sites G ρ l' :=
  ⟨fun j hj => h.supp j (hl.subset hj), fun j hj => h.diam j (hl.subset hj),
    fun i => (reach_mono (hl.map G) Subset.rfl).trans (h.cone i)⟩

theorem siteBall_mono (C : Finset (Site L)) {r r' : ℕ} (h : r ≤ r') : siteBall pos C r ⊆ siteBall pos C r' :=
  spinsAt_mono (nbhd_mono Subset.rfl h)

/-- **The sets of Lemma 9 on the torus** are the balls of the radii `ℓ`, `ℓ + ρ` and `2 ℓ`. -/
theorem TorusList.nested (h : TorusList pos sites G ρ l) (hρ : 2 * ρ ≤ ℓ) (C : Finset (Site L)) :
    Nested (fun j => spinsAt pos (sites j)) G (siteBall pos C ℓ) (siteBall pos C (2 * ℓ)) l
      (siteBall pos C (ℓ + ρ)) := by
  refine ⟨h.supp, siteBall_mono C (Nat.le_add_right _ _), fun j hj hmeet y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hmeet
    obtain ⟨x, hx, h1⟩ := mem_siteBall.mp hv2
    exact mem_siteBall.mpr ⟨x, hx, (Site.dist_triangle x (pos v) (pos y)).trans
      (Nat.add_le_add h1 (h.diam j hj _ (mem_spinsAt.mp hv1) _ (mem_spinsAt.mp (h.supp j hj hy))))⟩
  · obtain ⟨i, hi, h1⟩ := mem_reach_iff.mp hy
    obtain ⟨x, hx, h2⟩ := mem_siteBall.mp hi
    have h3 : posDist pos i y ≤ ρ := mem_distBall.mp (h.cone i h1)
    rw [posDist] at h3
    exact mem_siteBall.mpr ⟨x, hx, (Site.dist_triangle x (pos i) (pos y)).trans (by omega)⟩

/-- The gate is far from the complement of the ball. -/
theorem le_dist_of_notMem (hg : g.supp ⊆ spinsAt pos S) (hS : DiamLE S ρ) {y z : V}
    (hy : y ∉ siteBall pos (core S) ℓ) (hz : z ∈ g.supp) : ℓ + 1 ≤ posDist pos y z + ρ := by
  have h1 := mem_spinsAt.mp (hg hz)
  obtain ⟨x, hx, e⟩ := core_eq_of_mem h1
  have h2 : ¬ Site.dist x (pos y) ≤ ℓ := fun h =>
    hy (mem_siteBall.mpr ⟨x, by rw [e]; exact mem_singleton_self x, h⟩)
  have h3 := hS x hx (pos z) h1
  have h4 := Site.dist_triangle x (pos z) (pos y)
  rw [Site.dist_comm (pos z)] at h4
  rw [posDist]; omega

/-- The gate is far from the cones of the regions that cross the boundary of the ball. -/
theorem TorusList.le_dist_of_crossed (h : TorusList pos sites G ρ l) (hg : g.supp ⊆ spinsAt pos S)
    (hS : DiamLE S ρ) {j : ι} (hj : j ∈ l)
    (hc : ¬ (Disjoint (spinsAt pos (sites j)) (siteBall pos (core S) ℓ) ∨
      spinsAt pos (sites j) ⊆ siteBall pos (core S) ℓ)) {i : V} (hi : i ∈ spinsAt pos (sites j)) {y z : V}
    (hy : y ∈ reach (l.map G) {i}) (hz : z ∈ g.supp) : ℓ + 1 ≤ posDist pos y z + 3 * ρ := by
  rw [not_or] at hc
  obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hc.2
  have h1 := le_dist_of_notMem (ℓ := ℓ) hg hS hb2 hz
  have h2 : posDist pos i y ≤ ρ := mem_distBall.mp (h.cone i hy)
  have h3 := h.diam j hj _ (mem_spinsAt.mp hb1) _ (mem_spinsAt.mp hi)
  have h4 := Site.dist_triangle (pos b) (pos i) (pos z)
  have h5 := Site.dist_triangle (pos i) (pos y) (pos z)
  rw [posDist] at h1 h2 ⊢; omega

theorem norm_le_of_unitary_or_weak {δ : ℝ} (hδ : 0 ≤ δ) (hg : g.IsUnitary ∨ g.size ≤ δ) :
    ‖g.op‖ ≤ 1 + δ ∧ ‖g.inv‖ ≤ 1 + δ := by
  rcases hg with hg | hg
  · exact ⟨hg.norm_op_le.trans (by linarith), hg.norm_inv_le.trans (by linarith)⟩
  · have h : ∀ A : Op V q, ‖A - 1‖ ≤ g.size → ‖A‖ ≤ 1 + δ := fun A hA => by
      have h1 : ‖A‖ ≤ ‖A - 1‖ + ‖(1 : Op V q)‖ := by simpa using norm_add_le (A - 1) (1 : Op V q)
      have h2 : ‖(1 : Op V q)‖ ≤ 1 := LocalProjection.norm_unitary_le_one (one_mem _)
      linarith
    exact ⟨h _ g.norm_op_sub_one_le, h _ g.norm_inv_sub_one_le⟩

/-- The numbers in the bound of the correction. -/
theorem correction_numbers {a b p e ξ κ : ℝ} {ℓ ρ : ℕ} (hξ : 0 < ξ) (hκ : 12 * κ * ξ ≤ 1) (hρ : 6 * ρ ≤ ℓ)
    (ha0 : 0 ≤ a) (ha : a ≤ 11 / 10) (hb : 10 / 11 ≤ b) (hp : 0 ≤ p) (he0 : 0 ≤ e)
    (he : e ≤ Real.exp (κ * ℓ)) :
    (p * a ^ 2 * e ^ 2 * Real.exp (-((ℓ + 1 - 3 * ρ : ℕ) / ξ)) + 0) / b ^ 2 ≤
      2 * p * Real.exp (-(ℓ / (3 * ξ))) := by
  have h1 : (ℓ : ℝ) / 2 ≤ ((ℓ + 1 - 3 * ρ : ℕ) : ℝ) := by
    have h2 : ℓ ≤ 2 * (ℓ + 1 - 3 * ρ) := by omega
    have h3 : (ℓ : ℝ) ≤ 2 * ((ℓ + 1 - 3 * ρ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h4 : e ^ 2 * Real.exp (-((ℓ + 1 - 3 * ρ : ℕ) / ξ)) ≤ Real.exp (-(ℓ / (3 * ξ))) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0 he 2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : ((ℓ : ℝ) / 2) / ξ ≤ ((ℓ + 1 - 3 * ρ : ℕ) : ℝ) / ξ := div_le_div_of_nonneg_right h1 hξ.le
    have h6 : 2 * (κ * ℓ) ≤ ℓ / (6 * ξ) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (κ * ℓ) * (6 * ξ) = (12 * κ * ξ) * ℓ := by ring
        _ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hκ hℓ
        _ = ℓ := one_mul _
    have h7 : (ℓ : ℝ) / 2 / ξ = ℓ / (6 * ξ) + ℓ / (3 * ξ) := by field_simp; ring
    push_cast at h5 ⊢
    linarith
  have h8 : a ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h9 : (10 / 11 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
  have hE := (Real.exp_pos (-(ℓ / (3 * ξ)))).le
  rw [add_zero, div_le_iff₀ (by linarith [show (0 : ℝ) < (10 / 11) ^ 2 by norm_num])]
  calc p * a ^ 2 * e ^ 2 * Real.exp (-((ℓ + 1 - 3 * ρ : ℕ) / ξ))
      = p * a ^ 2 * (e ^ 2 * Real.exp (-((ℓ + 1 - 3 * ρ : ℕ) / ξ))) := by ring
    _ ≤ p * (11 / 10) ^ 2 * Real.exp (-(ℓ / (3 * ξ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h8 hp) h4 (by positivity) (by positivity)
    _ = (p * Real.exp (-(ℓ / (3 * ξ)))) * (11 / 10) ^ 2 := by ring
    _ ≤ (p * Real.exp (-(ℓ / (3 * ξ)))) * (2 * (10 / 11) ^ 2) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ (p * Real.exp (-(ℓ / (3 * ξ)))) * (2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- **Lemma 9.** Let `φ` be the vector prepared from the word `w` by the gates of the list `l`, and let `g` be
the next gate. It is unitary or close to one, and it acts at the sites `S`. Let `ρ` bound the diameters and
the cones, and let `ℓ ≥ 6 ρ`. Let the correlations in all vectors prepared by parts of the list decay with the
length `ξ`, and let the boundary of the ball of radius `ℓ` cost at most `e^{κ ℓ}` with `12 κ ξ ≤ 1` (Eq.
(59)). Then `g φ = c V (1 + R) φ` with the explicit matrices `V = unitPart` and `R = correction` on the ball
of radius `2 ℓ`. The matrix `V` is unitary, `c > 0`, and `‖R‖ ≤ 2 (2 + 3 n) e^{-ℓ / (3 ξ)}`, where `n` is the
size of the support of `g`. -/
theorem TorusList.lemma9 (h : TorusList pos sites G ρ l) (hρ : 6 * ρ ≤ ℓ) (hg : g.supp ⊆ spinsAt pos S)
    (hS : DiamLE S ρ) (hg1 : g.IsUnitary ∨ g.size ≤ 1 / 10) {ξ κ : ℝ} (hξ : 0 < ξ) (hκ : 12 * κ * ξ ≤ 1)
    (hdec : PartsDecay (posDist pos) ξ w (l.map G)) {reg : ι → Finset V}
    (hreg : reg = fun j => spinsAt pos (sites j))
    {I N : Finset V} (hI : I = siteBall pos (core S) ℓ) (hN : N = siteBall pos (core S) (2 * ℓ))
    (hedge : ‖edge reg G I N l‖ * ‖(edge reg G I N l)⁻¹‖ ≤ Real.exp (κ * ℓ)) :
    unitPart reg G w I N g l ∈ unitary (Op V q) ∧ SupportedOn N (unitPart reg G w I N g l) ∧
    0 < scale reg G w I N g l ∧
    SupportedOn N (correction reg G w I N g l (scale reg G w I N g l)) ∧
    ‖correction reg G w I N g l (scale reg G w I N g l)‖ ≤ 2 * (2 + 3 * #g.supp) * Real.exp (-(ℓ / (3 * ξ))) ∧
    g.op *ᵥ (gprod (l.map G) *ᵥ Pi.single w 1) = (scale reg G w I N g l : ℂ) •
      ((unitPart reg G w I N g l * (1 + correction reg G w I N g l (scale reg G w I N g l))) *ᵥ
        (gprod (l.map G) *ᵥ Pi.single w 1)) := by
  subst hreg hI hN
  have hn := h.nested (ℓ := ℓ) (by omega) (core S)
  have hgN : g.supp ⊆ siteBall pos (core S) (2 * ℓ) := fun z hz => by
    have h1 := mem_spinsAt.mp (hg hz)
    obtain ⟨x, hx, e⟩ := core_eq_of_mem h1
    exact mem_siteBall.mpr ⟨x, by rw [e]; exact mem_singleton_self x, (hS x hx _ h1).trans (by omega)⟩
  obtain ⟨h1, h2⟩ := norm_le_of_unitary_or_weak (by norm_num) hg1
  have hc := scale_pos (reg := fun j => spinsAt pos (sites j)) (G := G) (w := w)
    (I := siteBall pos (core S) ℓ) (N := siteBall pos (core S) (2 * ℓ)) (g := g) (l := l)
  have hcb := (scale_bounds (reg := fun j => spinsAt pos (sites j)) (G := G) (w := w)
    (I := siteBall pos (core S) ℓ) (N := siteBall pos (core S) (2 * ℓ)) (g := g) (l := l) (a := 11 / 10)
    (by norm_num) (h1.trans (by norm_num)) (h2.trans (by norm_num))).1
  refine ⟨unitPart_mem_unitary, hn.supportedOn_unitPart hgN, hc, hn.supportedOn_correction hgN, ?_,
    hn.op_mulVec hc⟩
  have h3 := hn.norm_correction_le (isDist_posDist pos) hdec (m := ℓ + 1 - 3 * ρ) (by omega)
    (fun y hy z hz => by have := le_dist_of_notMem (ℓ := ℓ) hg hS hy hz; omega)
    (fun j hj hcr i hi y hy z hz => by have := h.le_dist_of_crossed hg hS hj hcr hi hy hz; omega) (δ := 0) hc
    (by rw [sub_self, abs_zero])
  exact h3.trans (correction_numbers hξ hκ hρ (norm_nonneg _) (h1.trans (by norm_num)) (by
    refine le_trans ?_ hcb; norm_num) (by positivity) (by positivity) hedge)

end TorusGate

/-! ### The normal form of the whole list on the torus -/

section TorusList
variable {L : ℕ} [NeZero L] {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {pos : V → Site L}
  {sites : ι → Finset (Site L)} {G : ι → Gate V q} {ρ ℓ : ℕ} {w : Word V q}

theorem nbhd_eq_distNbhd (Z : Finset (Site L)) (r : ℕ) : nbhd Z r = distNbhd Site.dist Z r := by
  ext y; rw [mem_nbhd, mem_distNbhd]

omit [NeZero L] in
theorem disjoint_spinsAt {S S' : Finset (Site L)} (h : Disjoint S S') :
    Disjoint (spinsAt pos S) (spinsAt pos S') :=
  Finset.disjoint_left.mpr fun _ hv hv' => Finset.disjoint_left.mp h (mem_spinsAt.mp hv) (mem_spinsAt.mp hv')

/-- Two sites in the ball about at most one centre. -/
theorem dist_le_of_mem_nbhd_core {S : Finset (Site L)} {r : ℕ} {x y : Site L} (hx : x ∈ nbhd (core S) r)
    (hy : y ∈ nbhd (core S) r) : Site.dist x y ≤ 2 * r := by
  obtain ⟨a, ha, h1⟩ := mem_nbhd.mp hx
  obtain ⟨b, hb, h2⟩ := mem_nbhd.mp hy
  obtain rfl := card_le_one.mp (card_core_le S) a ha b hb
  have h3 := Site.dist_triangle x a y
  rw [Site.dist_comm] at h1
  omega

/-- **The normal form of a branch vector** (the end of Section 7.3). The list comes in classes. In every class
the balls of radius `2 ℓ` about the gates are disjoint. Under the hypotheses of Lemma 9 for every gate, the
vector is a positive number times `U ∏ (1 + R_j') |w⟩`. The matrix `U` is a product of unitary matrices on
balls of radius `2 ℓ`, so it moves the support of an operator by at most `4 ℓ` in every class. The matrices
`R_j'` are the corrections of the gates, conjugated by unitary matrices. They are small, and they act near the
gates. -/
theorem TorusList.normal_form {cs : List (List ι)} (h : TorusList pos sites G ρ cs.flatten) (hρ : 6 * ρ ≤ ℓ)
    (hG : ∀ j ∈ cs.flatten, (G j).IsUnitary ∨ (G j).size ≤ 1 / 10) {ξ κ : ℝ} (hξ : 0 < ξ)
    (hκ : 12 * κ * ξ ≤ 1)
    (hdec : PartsDecay (posDist pos) ξ w (cs.flatten.map G))
    (hedge : ∀ l₁ j l₂, cs.flatten = l₁ ++ j :: l₂ →
      ‖edge (fun j => spinsAt pos (sites j)) G (siteBall pos (core (sites j)) ℓ)
        (siteBall pos (core (sites j)) (2 * ℓ)) l₂‖ *
      ‖(edge (fun j => spinsAt pos (sites j)) G (siteBall pos (core (sites j)) ℓ)
        (siteBall pos (core (sites j)) (2 * ℓ)) l₂)⁻¹‖ ≤ Real.exp (κ * ℓ))
    (hcs : ∀ m ∈ cs, m.Pairwise fun i j =>
      Disjoint (nbhd (core (sites i)) (2 * ℓ)) (nbhd (core (sites j)) (2 * ℓ)))
    {n : ℕ} (hn : ∀ j ∈ cs.flatten, #(G j).supp ≤ n) :
    ∃ (c : ℝ) (U : Op V q) (Rs : List (Op V q)), 0 < c ∧ U ∈ unitary (Op V q) ∧
      gprod (cs.flatten.map G) *ᵥ Pi.single w 1 = (c : ℂ) • ((U * (Rs.map (1 + ·)).prod) *ᵥ Pi.single w 1) ∧
      List.Forall₂ (fun j B => ‖B‖ ≤ 2 * (2 + 3 * n) * Real.exp (-(ℓ / (3 * ξ))) ∧
        SupportedOn (siteBall pos (core (sites j)) (2 * ℓ + cs.length * (4 * ℓ))) B) cs.flatten Rs ∧
      ∀ (Z : Finset (Site L)) (A : Op V q), SupportedOn (spinsAt pos Z) A →
        SupportedOn (siteBall pos Z (cs.length * (4 * ℓ))) (Uᴴ * A * U) := by
  set reg : ι → Finset V := fun j => spinsAt pos (sites j) with hreg
  set I : ι → Finset V := fun j => siteBall pos (core (sites j)) ℓ with hI
  set N : ι → Finset V := fun j => siteBall pos (core (sites j)) (2 * ℓ) with hN
  set U : ι → List ι → Op V q := fun j l => unitPart reg G w (I j) (N j) (G j) l with hU
  set c : ι → List ι → ℝ := fun j l => scale reg G w (I j) (N j) (G j) l with hc
  set R : ι → List ι → Op V q := fun j l => correction reg G w (I j) (N j) (G j) l (c j l) with hR
  set P : ι → Finset (Site L) := fun j => nbhd (core (sites j)) (2 * ℓ) with hP
  have hone : ∀ l₁ j l₂, cs.flatten = l₁ ++ j :: l₂ → _ := fun l₁ j l₂ e => by
    have hsub : (j :: l₂).Sublist cs.flatten := e ▸ List.sublist_append_right l₁ (j :: l₂)
    have hl₂ : l₂.Sublist cs.flatten := (List.sublist_cons_self j l₂).trans hsub
    have hj : j ∈ cs.flatten := hsub.subset List.mem_cons_self
    exact (h.sublist hl₂).lemma9 (w := w) hρ (h.supp j hj) (h.diam j hj) (hG j hj) hξ hκ
      (hdec.sublist (hl₂.map G)) hreg rfl rfl (hedge l₁ j l₂ e)
  have hUu : ∀ j l, U j l ∈ unitary (Op V q) := fun j l => unitPart_mem_unitary
  have hUs : ∀ l₁ j l₂, cs.flatten = l₁ ++ j :: l₂ → SupportedOn (spinsAt pos (P j)) (U j l₂) :=
    fun l₁ j l₂ e => (hone l₁ j l₂ e).2.1
  -- the supports after a conjugation with a part of the product
  have hconj : ∀ l₁ l₂, cs.flatten = l₁ ++ l₂ → ∀ (Z : Finset (Site L)) (A : Op V q),
      SupportedOn (spinsAt pos Z) A → SupportedOn (siteBall pos Z (cs.length * (4 * ℓ)))
        ((unitaries U l₂)ᴴ * A * unitaries U l₂) := fun l₁ l₂ e Z A hA => by
    obtain ⟨cs', hcs', rfl⟩ :=
      exists_layers_of_sublist (e ▸ List.sublist_append_right l₁ l₂ : l₂.Sublist cs.flatten)
    have h1 : ∀ m' ∈ cs', ∃ m ∈ cs, m'.Sublist m := by
      clear e hdec hedge hn hone hUs hG h
      induction hcs' with
      | nil => simp
      | @cons m' m _ _ h2 _ ih =>
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨m, List.mem_cons_self, h2⟩
        · obtain ⟨m₁, h3, h4⟩ := ih (fun m hm => hcs m (List.mem_cons_of_mem _ hm)) r hr
          exact ⟨m₁, List.mem_cons_of_mem _ h3, h4⟩
    have h2 := (spread_flatten_subset (P := P) (D := 4 * ℓ) Site.isDist cs' Z (fun m' hm' => by
      obtain ⟨m, hm, h3⟩ := h1 m' hm'
      exact (hcs m hm).sublist h3) fun m' _ j _ x hx y hy => by
        have := dist_le_of_mem_nbhd_core hx hy; omega).1
    have h3 := (conj_unitaries (P := P) (σ := spinsAt pos) disjoint_spinsAt spinsAt_mono hUu
      (l := cs'.flatten) (fun l₁' j l₂' e' => hUs (l₁ ++ l₁') j l₂' (by rw [e, e', List.append_assoc])) hA).2
    refine h3.mono (spinsAt_mono (h2.trans ?_))
    rw [← nbhd_eq_distNbhd]
    exact nbhd_mono Subset.rfl (Nat.mul_le_mul_right _ hcs'.length_eq.le)
  refine ⟨scales c cs.flatten, unitaries U cs.flatten, corrections U R cs.flatten,
    scales_pos (fun j l => scale_pos) _, unitaries_mem_unitary hUu _,
    gprod_mulVec_eq_normal hUu fun l₁ j l₂ e => (hone l₁ j l₂ e).2.2.2.2.2, ?_,
    fun Z A hA => hconj [] _ rfl Z A hA⟩
  -- the corrections
  have key : ∀ l₂ l₁, cs.flatten = l₁ ++ l₂ → List.Forall₂ (fun j B =>
      ‖B‖ ≤ 2 * (2 + 3 * n) * Real.exp (-(ℓ / (3 * ξ))) ∧
        SupportedOn (siteBall pos (core (sites j)) (2 * ℓ + cs.length * (4 * ℓ))) B) l₂
          (corrections U R l₂) := by
    intro l₂
    induction l₂ with
    | nil => intro _ _; exact .nil
    | cons j l₂ ih =>
      intro l₁ e
      have e' : cs.flatten = (l₁ ++ [j]) ++ l₂ := by rw [e, List.append_assoc]; rfl
      obtain ⟨-, -, -, h3, h4, -⟩ := hone l₁ j l₂ e
      have hj : j ∈ cs.flatten := e ▸ List.mem_append_right _ List.mem_cons_self
      refine .cons ⟨?_, ?_⟩ (ih _ e')
      · have hW := unitaries_mem_unitary hUu l₂
        rw [CStarRing.norm_mul_mem_unitary _ hW]
        refine ((CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hW)).le.trans h4).trans ?_
        have h5 : (#(G j).supp : ℝ) ≤ n := by exact_mod_cast hn j hj
        gcongr
      · have h6 := hconj _ l₂ e' (P j) (R j l₂) h3
        rw [siteBall, hP, nbhd_nbhd] at h6
        exact h6
  exact key cs.flatten [] rfl

end TorusList

end Normal
end LocalExpectations
