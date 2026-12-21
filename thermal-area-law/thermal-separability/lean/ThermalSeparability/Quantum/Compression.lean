import ThermalSeparability.Quantum.ScalarTest

/-!
# Compression of the square-root correlation

An HS interpolation proof of the direction of monotonicity. The
isometry on each edge is exactly the partial trace identity.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def sandwich (ρ : State A) (M : Op A) : Op A :=
  cp ρ (1/4) * M * cp ρ (1/4)

theorem kms_square (ρ : State A) (M : Op A) :
    kmsValue ρ M = matHsNorm (sandwich ρ M)^2 := by
  have e : (cp ρ (1/4))ᴴ = cp ρ (1/4) := by rw [cp_star]; norm_num
  have h : cp ρ (1/4)*cp ρ (1/4) = ρ.eval sqrt := by
    rw [cp_mul,← cp_half]; norm_num
  unfold kmsValue sandwich
  rw [matHsNorm_sq, matHsNormSq,matInner,conjTranspose_mul,conjTranspose_mul,e,
    ← Matrix.mul_assoc,← h]
  conv_rhs => rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc]

def deform (ρ : State (A × B)) (X : Op A) (z : ℂ) : Op (A × B) :=
  cp ρ (z/2) * fstOp A B (cp (left ρ) (-(z/2)) * X * cp (left ρ) (-((1-z)/2))) *
    cp ρ ((1-z)/2)

variable {ρ : State (A × B)}

theorem deform_middle (hp : ρ.Faithful) (M : Op A) :
    deform ρ (sandwich (left ρ) M) (1/2) = sandwich ρ (fstOp A B M) := by
  have e : (1/2/2 : ℂ) = 1/4 := by norm_num
  rw [deform,e,show ((1-1/2)/2 : ℂ) = 1/4 by norm_num, sandwich,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,cp_mul,neg_add_cancel,
    cp_full _ (faithful_left hp),one_mul,Matrix.mul_assoc M,cp_mul,add_neg_cancel,
    cp_full _ (faithful_left hp),mul_one]
  rfl

theorem deform_right (hp : ρ.Faithful) (X : Op A) (t : ℝ) :
    matHsNorm (deform ρ X (1 + t*Complex.I)) = matHsNorm X := by
  let z : ℂ := (↑(t/2:ℝ))*Complex.I
  let Y := cp (left ρ) (-z) * X * cp (left ρ) z
  have hz : z = t*Complex.I/2 := by unfold z; push_cast; ring
  have hz' : -z = ↑(-(t/2):ℝ)*Complex.I := by simp [z]
  have hl := faithful_left hp
  have h1 : cp ρ z ∈ unitaryGroup _ ℂ := cp_unitary ρ hp _
  have h2 : cp ρ (-z) ∈ unitaryGroup _ ℂ := by rw [hz']; exact cp_unitary ρ hp _
  have h3 : cp (left ρ) z ∈ unitaryGroup _ ℂ := cp_unitary _ hl _
  have h4 : cp (left ρ) (-z) ∈ unitaryGroup _ ℂ := by rw [hz']; exact cp_unitary _ hl _
  have he : deform ρ X (1+t*Complex.I) =
      cp ρ z * (cp ρ (1/2) * fstOp A B (invRoot (left ρ) * Y)) * cp ρ (-z) := by
    rw [deform, show (1 + (t:ℂ)*Complex.I)/2 = z + 1/2 by rw [hz]; ring,
      show (1 - (1 + (t:ℂ)*Complex.I))/2 = -z by rw [hz]; ring,
      neg_neg, show -(z + 1/2) = -(1/2) + -z by ring,
      ← cp_mul ρ z, ← cp_mul (left ρ) (-(1/2))]
    simp only [Y,invRoot,Matrix.mul_assoc]
  rw [he,matHsNorm_mul_unitary_right h2,matHsNorm_mul_unitary_left h1]
  have hm : restrictTo (Equiv.refl (A × B)) ρ.mat = (left ρ).mat := by rw [left_mat]; rfl
  change matHsNorm (cp ρ (1/2) * includeAt (Equiv.refl (A × B)) _) = _
  rw [hs_weighted hl _ hm]
  unfold Y
  rw [matHsNorm_mul_unitary_right h3,matHsNorm_mul_unitary_left h4]

theorem deform_left (hp : ρ.Faithful) (X : Op A) (t : ℝ) :
    matHsNorm (deform ρ X (t*Complex.I)) = matHsNorm X := by
  have he : (deform ρ X (t*Complex.I))ᴴ = deform ρ Xᴴ (1+t*Complex.I) := by
    simp only [deform,conjTranspose_mul,← embed_star,cp_star,star_div₀,
      star_neg,star_sub,star_one,star_ofNat,Complex.star_def,
      map_mul,Complex.conj_ofReal,Complex.conj_I]
    simp only [mul_neg,sub_neg_eq_add,sub_add_cancel_left,neg_div,Matrix.mul_assoc]
  rw [←matHsNorm_conjTranspose,he,deform_right hp,matHsNorm_conjTranspose]

theorem deform_diff (hp : ρ.Faithful) (X : Op A) : Differentiable ℂ (deform ρ X) := by
  have h : Differentiable ℂ (cp ρ) := fun z => (cp_deriv hp z).differentiableAt
  have g : Differentiable ℂ (cp (left ρ)) :=
    fun z => (cp_deriv (faithful_left hp) z).differentiableAt
  have he : Differentiable ℂ (fun Y => fstOp A B Y) :=
    (LinearMap.toContinuousLinearMap (fstOp A B).toLinearMap).differentiable
  unfold deform
  fun_prop

theorem deform_bound (ρ : State (A × B)) (X : Op A) {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1) :
    ‖deform ρ X z‖ ≤ ‖cp (left ρ) (-1)‖ * ‖X‖ * ‖cp (left ρ) (-1)‖ := by
  have ha : 0 ≤ (z/2).re := by simp; linarith
  have hb : 0 ≤ ((1-z)/2).re := by simp; linarith
  have hc : (z/2).re ≤ 1/2 := by simp; linarith
  have hd : ((1-z)/2).re ≤ 1/2 := by simp; linarith
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ((cp_ball ρ hb).op hb)).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball ρ ha).op ha)).trans
  apply (embed_norm _ _).trans
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (cp_neg_bound _ hc) (norm_nonneg X))) (cp_neg_bound _ hd) (norm_nonneg _) (by positivity)

end ThermalSeparability
