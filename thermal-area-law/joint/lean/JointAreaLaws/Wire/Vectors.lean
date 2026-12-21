import JointAreaLaws.Wire.Gap

/-! Basic vector identities in the computational basis. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Gibbs Finset Lower
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X : Type} [Fintype X]
def pair (u v : X → ℂ) := star u ⬝ᵥ v

@[simp] theorem pair_self (v : X → ℂ) : pair v v = (mass v:ℂ) := mass_c _
@[simp] theorem pair_zero (v : X → ℂ) : pair v 0 = 0 := dotProduct_zero _
@[simp] theorem zero_pair (v : X → ℂ) : pair 0 v = 0 := by simp [pair]

theorem pair_flip (u v : X → ℂ) : pair u v = star (pair v u) := star_dotProduct _ _

@[simp] theorem pair_add (u v w : X → ℂ) : pair (u+v) w = pair u w + pair v w := by
  simp only [pair,star_add,add_dotProduct]
@[simp] theorem pair_add' (u v w : X → ℂ) : pair u (v+w) = pair u v + pair u w :=
  dotProduct_add _ _ _
@[simp] theorem pair_sub (u v w : X → ℂ) : pair (u-v) w = pair u w - pair v w := by
  simp only [pair,star_sub,sub_dotProduct]
@[simp] theorem pair_sub' (u v w : X → ℂ) : pair u (v-w) = pair u v - pair u w :=
  dotProduct_sub _ _ _

@[simp] theorem pair_smul (u v : X → ℂ) (a : ℂ) : pair (a • u) v = star a * pair u v := by
  rw [pair,star_smul,smul_dotProduct];rfl
@[simp] theorem pair_smul' (u v : X → ℂ) (a : ℂ) : pair u (a • v) = a*pair u v :=
  dotProduct_smul _ _ _

theorem pair_adj (M : Op X) (u v : X → ℂ) : pair (M *ᵥ u) v = pair u (Mᴴ *ᵥ v) := by
  rw [pair,pair,star_mulVec,dotProduct_mulVec]

theorem pair_selfadj {M : Op X} (h : M.IsHermitian) (u v : X → ℂ) :
    pair (M *ᵥ u) v = pair u (M *ᵥ v) := by rw [pair_adj,h.eq]

theorem pair_cauchy (u v : X → ℂ) : ‖pair u v‖ ≤ len u * len v := by
  let x : EuclideanSpace ℂ X := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ X := WithLp.toLp 2 v
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  exact h

theorem len_nn (u : X → ℂ) : 0 ≤ len u := norm_nonneg _

theorem len_smul (u : X → ℂ) (a : ℂ) : len (a • u) = ‖a‖ * len u :=
  norm_smul a (WithLp.toLp 2 u)

theorem pair_abs (u v : X → ℂ) : |(pair u v).re| ≤ len u * len v :=
  (Complex.abs_re_le_norm _).trans (pair_cauchy _ _)

theorem form_eq (M : Op X) (u : X → ℂ) : form M u = (pair u (M *ᵥ u)).re := rfl

theorem form_scalar (M : Op X) (u : X → ℂ) (a : ℂ) :
    form M (a • u) = ‖a‖^2 * form M u := by
  rw [form_eq,mulVec_smul,pair_smul,pair_smul',← mul_assoc,Complex.star_def,
    mul_comm (starRingEnd ℂ a),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,form_eq]

theorem mass_scale (u : X → ℂ) (a : ℂ) : mass (a • u) = ‖a‖^2 * mass u := by
  rw [← len_sq,← len_sq,len_smul,mul_pow]

theorem diagonal_sum {M : Op X} (h : M.IsHermitian) (u v : X → ℂ) :
    form M (u+v) = form M u + form M v + 2*(pair u (M *ᵥ v)).re := by
  have he : pair v (M *ᵥ u) = star (pair u (M *ᵥ v)) := by rw [pair_flip v,pair_selfadj h]
  simp only [form_eq,mulVec_add,pair_add,pair_add',he,Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

theorem diagonal_diff {M : Op X} (h : M.IsHermitian) (u v : X → ℂ) :
    form M (u-v) = form M u + form M v - 2*(pair u (M *ᵥ v)).re := by
  have he : pair v (M *ᵥ u) = star (pair u (M *ᵥ v)) := by rw [pair_flip v,pair_selfadj h]
  simp only [form_eq,mulVec_sub,pair_sub,pair_sub',he,Complex.sub_re,Complex.star_def,Complex.conj_re]
  ring

variable [DecidableEq X]

theorem len_op (M : Op X) (v : X → ℂ) : len (M *ᵥ v) ≤ ‖M‖ * len v :=
  l2_opNorm_mulVec M (WithLp.toLp 2 v)

theorem form_abs (M : Op X) (v : X → ℂ) : |form M v| ≤ ‖M‖ * mass v := by
  apply (pair_abs v (M *ᵥ v)).trans
  refine (mul_le_mul_of_nonneg_left (len_op _ _) (len_nn _)).trans_eq ?_
  rw [← len_sq];ring

theorem mass_orth (u v : X → ℂ) (h : pair u v = 0) : mass (u+v) = mass u + mass v := by
  have he := diagonal_sum (M := (1:Op X)) (by simp [IsHermitian]) u v
  simpa [one_mulVec,h] using he

end JointAreaLaws.Wire
