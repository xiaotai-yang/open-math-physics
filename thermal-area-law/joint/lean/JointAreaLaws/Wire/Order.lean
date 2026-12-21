import JointAreaLaws.Wire.Ising

/-! Order and tensor-product facts used to assemble wire estimates. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix CkgGap Lower Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem of_form {A B : Op X} (ha : A.IsHermitian) (hb : B.IsHermitian) (h : ∀ v,form A v ≤ form B v) :
    A ≤ B := by
  have he := hb.sub ha
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨he,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · change 0 ≤ form (B-A) v
    rw [form_sub];exact sub_nonneg.mpr (h v)
  · have ht := pair_flip v ((B-A) *ᵥ v)
    rw [pair_selfadj he,Complex.star_def] at ht
    have hh := congrArg Complex.im ht
    rw [Complex.conj_im] at hh
    change 0 = (pair _ _).im
    linarith

omit [DecidableEq X] in
theorem to_form {A B : Op X} (h : A ≤ B) (v : X → ℂ) : form A v ≤ form B v := by
  rw [← sub_nonneg,← form_sub]
  exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (Matrix.le_iff.mp h)).2 v)).1

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem sum_kron (s : Finset I) (P : I → Op X) (M : Op Y) :
    (∑ i ∈ s,P i) ⊗ₖ M = ∑ i ∈ s,P i ⊗ₖ M := by
  ext;simp [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem kron_sum (P : Op X) (s : Finset I) (M : I → Op Y) :
    P ⊗ₖ (∑ i ∈ s,M i) = ∑ i ∈ s,P ⊗ₖ M i := by
  ext;simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

omit [DecidableEq X] [DecidableEq Y] in
theorem kron_mono {P : Op X} (hp : P.PosSemidef) {A B : Op Y} (h : A ≤ B) :
    P ⊗ₖ A ≤ P ⊗ₖ B := by
  have he : P ⊗ₖ B - P ⊗ₖ A = P ⊗ₖ (B-A) := by ext;simp [kroneckerMap_apply,mul_sub]
  rw [Matrix.le_iff,he]
  exact hp.kronecker (Matrix.le_iff.mp h)

omit [DecidableEq X] in
theorem scalar_mono {P : Op X} (hp : P.PosSemidef) {a b : ℝ} (h : a ≤ b) :
    (a:ℂ) • P ≤ (b:ℂ) • P := by
  rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
  exact posSemidef_smul_nonneg hp (sub_nonneg.mpr h)

omit [DecidableEq X] in
theorem form_hermitian {M : Op X} (h : M.IsHermitian) (x : X → ℂ) :
    (form M x:ℂ) = pair x (M *ᵥ x) := by
  have he := pair_flip x (M *ᵥ x)
  rw [pair_selfadj h,Complex.star_def] at he
  apply Complex.ext
  · rfl
  have ht := congrArg Complex.im he
  rw [Complex.conj_im] at ht
  rw [Complex.ofReal_im];linarith

theorem projection_norm {P : Op X} (hp : Pᴴ = P) (he : P * P = P) : ‖P‖ ≤ 1 := by
  have h : ‖Pᴴ*P‖ = ‖P‖*‖P‖ := CStarRing.norm_star_mul_self
  rw [hp,he] at h
  nlinarith

end JointAreaLaws.Wire
