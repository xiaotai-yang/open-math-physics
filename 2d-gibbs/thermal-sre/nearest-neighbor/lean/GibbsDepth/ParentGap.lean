import GibbsDepth.OneAngle

/-!
# Lemma 37, second part: a uniform gap for commuting idempotents

Let `q_i` be commuting idempotents, not necessarily self-adjoint, and put `H = ∑ q_i† q_i`. If the
row sums of `‖[q_i, q_j†]‖` over `j ≠ i` are at most `χ`, then `H² ≥ (1 - χ) H`, Eq. (523).
Every nonzero eigenvalue of `H` is therefore at least `1 - χ`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The auxiliary Hamiltonian of Eq. (517). -/
def parent (Q : ι → Matrix n n ℂ) : Matrix n n ℂ := ∑ i, (Q i)ᴴ * Q i

theorem parent_isHermitian (Q : ι → Matrix n n ℂ) : (parent Q).IsHermitian := by
  rw [parent, IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun i _ => (isHermitian_conjTranspose_mul_self (Q i)).eq

theorem quad_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix n n ℂ) (v : n → ℂ) :
    quad (∑ i ∈ s, A i) v = ∑ i ∈ s, quad (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quad_add, ih]

theorem quad_parent (Q : ι → Matrix n n ℂ) (v : n → ℂ) :
    quad (parent Q) v = ∑ i, vnorm (Q i *ᵥ v) ^ 2 := by
  rw [parent, quad_sum]
  exact sum_congr rfl fun i _ => quad_gram _ _

/-- Eq. (520): for an idempotent, `‖q v‖ ≤ ‖q† q v‖`. -/
theorem idempotent_row_le {Q : Matrix n n ℂ} (hQ : Q * Q = Q) (v : n → ℂ) :
    vnorm (Q *ᵥ v) ≤ vnorm ((Qᴴ * Q) *ᵥ v) := by
  have h1 : vnorm (Q *ᵥ v) ^ 2 ≤ vnorm ((Qᴴ * Q) *ᵥ v) * vnorm (Q *ᵥ v) := by
    have e : ((vnorm (Q *ᵥ v) ^ 2 : ℝ) : ℂ) = star ((Qᴴ * Q) *ᵥ v) ⬝ᵥ (Q *ᵥ v) := by
      rw [← star_dotProduct_self, star_mulVec, star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
        conjTranspose_mul, conjTranspose_conjTranspose, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc, hQ]
    have := abs_inner_le ((Qᴴ * Q) *ᵥ v) (Q *ᵥ v)
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
    exact this
  by_contra h
  push Not at h
  nlinarith [vnorm_nonneg (Q *ᵥ v), vnorm_nonneg ((Qᴴ * Q) *ᵥ v)]

/-- Eqs. (521)-(522) for one pair of rows. -/
theorem pair_lower {Q R : Matrix n n ℂ} (hc : Q * R = R * Q) (v : n → ℂ) :
    -(‖Q * Rᴴ - Rᴴ * Q‖ * vnorm (Q *ᵥ v) * vnorm (R *ᵥ v)) ≤ quad ((Qᴴ * Q) * (Rᴴ * R)) v := by
  have e : (Qᴴ * Q) * (Rᴴ * R) = (Q * R)ᴴ * (Q * R) + Qᴴ * (Q * Rᴴ - Rᴴ * Q) * R := by
    have h1 : (Q * R)ᴴ = Qᴴ * Rᴴ := by rw [hc, conjTranspose_mul]
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e, quad_add, quad_gram]
  have h2 : |quad (Qᴴ * (Q * Rᴴ - Rᴴ * Q) * R) v| ≤
      ‖Q * Rᴴ - Rᴴ * Q‖ * vnorm (Q *ᵥ v) * vnorm (R *ᵥ v) := by
    have e2 : quad (Qᴴ * (Q * Rᴴ - Rᴴ * Q) * R) v =
        (star (Q *ᵥ v) ⬝ᵥ ((Q * Rᴴ - Rᴴ * Q) *ᵥ (R *ᵥ v))).re := by
      rw [quad, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [e2]
    refine (Complex.abs_re_le_norm _).trans ((abs_inner_le _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (vnorm_mulVec_le (Q * Rᴴ - Rᴴ * Q) (R *ᵥ v))
      (vnorm_nonneg (Q *ᵥ v))
    linarith
  have := (abs_le.mp h2).1
  nlinarith [sq_nonneg (vnorm ((Q * R) *ᵥ v))]

/-- **Eq. (523).** `H² ≥ (1 - χ) H` as quadratic forms. -/
theorem parent_sq_ge {Q : ι → Matrix n n ℂ} (hQ : ∀ i, Q i * Q i = Q i)
    (hc : ∀ i j, Q i * Q j = Q j * Q i) {χ : ℝ}
    (hχ : ∀ i, ∑ j ∈ univ.erase i, ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖ ≤ χ) (v : n → ℂ) :
    (1 - χ) * quad (parent Q) v ≤ quad (parent Q * parent Q) v := by
  set a : ι → ℝ := fun i => vnorm (Q i *ᵥ v) with ha
  set w : ι → ι → ℝ := fun i j => ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖ with hw
  have ha0 : ∀ i, 0 ≤ a i := fun i => vnorm_nonneg _
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => norm_nonneg _
  have hsymm : ∀ i j, w i j = w j i := by
    intro i j
    simp only [hw]
    rw [← Matrix.l2_opNorm_conjTranspose]
    congr 1
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hprod : parent Q * parent Q = ∑ i, ∑ j, ((Q i)ᴴ * Q i) * ((Q j)ᴴ * Q j) := by
    rw [parent, Matrix.sum_mul]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_sum]
  have hrow : ∀ i, a i ^ 2 - ∑ j ∈ univ.erase i, w i j * a i * a j ≤
      ∑ j, quad (((Q i)ᴴ * Q i) * ((Q j)ᴴ * Q j)) v := by
    intro i
    rw [← add_sum_erase univ _ (mem_univ i), sub_eq_add_neg, ← sum_neg_distrib]
    refine add_le_add ?_ (sum_le_sum fun j _ => pair_lower (hc i j) v)
    have h1 : quad (((Q i)ᴴ * Q i) * ((Q i)ᴴ * Q i)) v = vnorm (((Q i)ᴴ * Q i) *ᵥ v) ^ 2 := by
      have h2 : ((Q i)ᴴ * Q i)ᴴ = (Q i)ᴴ * Q i := (isHermitian_conjTranspose_mul_self (Q i)).eq
      conv_lhs => rw [show ((Q i)ᴴ * Q i) * ((Q i)ᴴ * Q i) =
        ((Q i)ᴴ * Q i)ᴴ * ((Q i)ᴴ * Q i) by rw [h2]]
      exact quad_gram _ _
    rw [h1]
    exact pow_le_pow_left₀ (ha0 i) (idempotent_row_le (hQ i) v) 2
  have hoff : ∑ i, ∑ j ∈ univ.erase i, w i j * a i * a j ≤ χ * ∑ i, a i ^ 2 := by
    have h1 : ∀ i j, w i j * a i * a j ≤ w i j * a i ^ 2 / 2 + w j i * a j ^ 2 / 2 := by
      intro i j
      rw [← hsymm i j]
      nlinarith [mul_nonneg (hw0 i j) (sq_nonneg (a i - a j))]
    have hswap : ∑ i, ∑ j ∈ univ.erase i, w j i * a j ^ 2 / 2 =
        ∑ i, ∑ j ∈ univ.erase i, w i j * a i ^ 2 / 2 := by
      rw [sum_comm' (s := univ) (t := fun i => univ.erase i) (t' := univ)
        (s' := fun j => univ.erase j)]
      intro x y
      simp [ne_comm]
    calc ∑ i, ∑ j ∈ univ.erase i, w i j * a i * a j
        ≤ ∑ i, ∑ j ∈ univ.erase i, (w i j * a i ^ 2 / 2 + w j i * a j ^ 2 / 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
      _ = ∑ i, ∑ j ∈ univ.erase i, w i j * a i ^ 2 := by
          simp only [sum_add_distrib]
          rw [hswap, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i, χ * a i ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hχ i) (sq_nonneg _)
      _ = χ * ∑ i, a i ^ 2 := by rw [mul_sum]
  rw [hprod, quad_sum, quad_parent]
  calc (1 - χ) * ∑ i, a i ^ 2 ≤ ∑ i, (a i ^ 2 - ∑ j ∈ univ.erase i, w i j * a i * a j) := by
        rw [sum_sub_distrib]; linarith
    _ ≤ ∑ i, quad (∑ j, ((Q i)ᴴ * Q i) * ((Q j)ᴴ * Q j)) v :=
        sum_le_sum fun i _ => (hrow i).trans_eq (quad_sum _ _ _).symm

/-- **Lemma 37, gap.** Every eigenvalue of `H` is zero or at least `1 - χ`. With `χ < 1/2`, as in
Eq. (519), the gap above the kernel is at least `1/2`. -/
theorem parent_gap {Q : ι → Matrix n n ℂ} (hQ : ∀ i, Q i * Q i = Q i)
    (hc : ∀ i j, Q i * Q j = Q j * Q i) {χ : ℝ}
    (hχ : ∀ i, ∑ j ∈ univ.erase i, ‖Q i * (Q j)ᴴ - (Q j)ᴴ * Q i‖ ≤ χ) (k : n) :
    (parent_isHermitian Q).eigenvalues k = 0 ∨ 1 - χ ≤ (parent_isHermitian Q).eigenvalues k := by
  set hH := parent_isHermitian Q
  have h1 := parent_sq_ge hQ hc hχ (eigvec hH k)
  have h2 : quad (parent Q * parent Q) (eigvec hH k) = hH.eigenvalues k ^ 2 := by
    rw [quad, ← mulVec_mulVec, mulVec_eigvec, mulVec_smul, mulVec_eigvec, dotProduct_smul,
      dotProduct_smul, star_dotProduct_self, vnorm_eigvec]
    simp [sq, ← Complex.ofReal_mul]
  rw [quad_eigvec, h2] at h1
  have h3 : 0 ≤ hH.eigenvalues k := by
    rw [← quad_eigvec hH k, quad_parent]; exact sum_nonneg fun _ _ => sq_nonneg _
  rcases h3.eq_or_lt with h | h
  · exact Or.inl h.symm
  · right; nlinarith

/-- The kernel of `H` is the common kernel of the rows. -/
theorem parent_mulVec_eq_zero {Q : ι → Matrix n n ℂ} {v : n → ℂ} :
    parent Q *ᵥ v = 0 ↔ ∀ i, Q i *ᵥ v = 0 := by
  constructor
  · intro h i
    have h1 : quad (parent Q) v = 0 := by rw [quad, h]; simp
    rw [quad_parent] at h1
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h1 i (mem_univ i)
    exact vnorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro h
    rw [parent, sum_mulVec]
    exact sum_eq_zero fun i _ => by rw [← mulVec_mulVec, h i, mulVec_zero]

end GibbsDepth
