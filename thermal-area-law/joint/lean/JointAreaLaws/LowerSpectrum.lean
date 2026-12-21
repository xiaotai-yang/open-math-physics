import JointAreaLaws.Reference

/-!
Spectral estimates for the reference interpolation. Only a lower bound on
the difference of the two exterior energies is needed. The positive part
can be arbitrarily large.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def difference (E K : Energy ι) :=
  Energy.ofHermitian (E.mat-K.mat) (E.hermitian.sub K.hermitian)

@[simp] theorem difference_mat (E K : Energy ι) :
    (difference E K).mat = E.mat-K.mat := Energy.ofHermitian_mat _ _

theorem energy_lower (E : Energy ι) (M : Op ι) (h : 0 ≤ E.mat + M) (i : ι) :
    -‖M‖ ≤ E.E i := by
  have he : E.Uᴴ * E.mat * E.U = diagonal (fun i => (E.E i:ℂ)) := by
    rw [Energy.mat]
    simp only [Matrix.mul_assoc,E.star_mul_U,mul_one]
    rw [← Matrix.mul_assoc,E.star_mul_U,one_mul]
  have hn := (Complex.nonneg_iff.mp
    (((show (E.mat+M).PosSemidef from h.posSemidef).conjTranspose_mul_mul_same E.U).diag_nonneg
      (i := i))).1
  rw [Matrix.mul_add,Matrix.add_mul,he,Matrix.add_apply,diagonal_apply_eq,Complex.add_re,
    Complex.ofReal_re] at hn
  have hu := (Complex.re_le_norm _).trans (Gibbs.entry_le_norm (E.Uᴴ * M * E.U) i i)
  rw [CStarRing.norm_mul_mem_unitary _ E.unit,CStarRing.norm_mem_unitary_mul _ (show E.Uᴴ ∈
    unitary _ from Unitary.star_mem E.unit)] at hu
  linarith

theorem heat_op (E : Energy ι) (z : ℂ) :
    opNorm (heat E z) = ‖fun i => Complex.exp (-z * E.E i)‖ := by
  rw [heat_spectral,opNorm_mul_unitary_right (unitaryGroup_conjTranspose E.unit),
    opNorm_mul_unitary_left E.unit,opNorm_diagonal]

theorem heat_op_at [Nonempty ι] (E : Energy ι) (z : ℂ) :
    ∃ i, opNorm (heat E z) ≤ exp (-z.re * E.E i) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => exp (-z.re*E.E i)) univ_nonempty
  refine ⟨i,?_⟩
  rw [heat_op]
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro j
  simpa [Complex.norm_exp,Complex.mul_re] using hi j (mem_univ j)

theorem heat_contraction [Nonempty ι] (E K : Energy ι) (h : K.mat ≤ E.mat)
    (z : ℂ) (hz : 0 ≤ z.re) : opNorm (heat (difference E K) z) ≤ 1 := by
  obtain ⟨i,hi⟩ := heat_op_at (difference E K) z
  have he := energy_lower (difference E K) 0 (by rw [difference_mat,add_zero,sub_nonneg]; exact h) i
  rw [norm_zero,neg_zero] at he
  exact hi.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) he))

namespace Net
variable [Nonempty ι] [Nonempty κ] {k : ℕ} {W : Fin k → Type}
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]

theorem exterior_diff (D G : Energy ι) (A B : Energy κ) :
    (exterior W (difference D G) (difference A B)).mat =
      (exterior W D A).mat - (exterior W G B).mat := by
  rw [exterior_mat,exterior_mat,exterior_mat,difference_mat,difference_mat]
  ext i j
  simp only [matKron,Matrix.sub_apply,Matrix.add_apply]
  ring

theorem exterior_difference_bound (D G : Energy ι) (A B : Energy κ)
    {E : Energy (Space ι κ W)} (h : (exterior W G B).mat ≤ E.mat)
    {c : ℝ} (hc : ‖E.mat - (exterior W D A).mat‖ ≤ c) (z : ℂ) (hz : 0 ≤ z.re) :
    opNorm (heat (difference D G) z) * opNorm (heat (difference A B) z) ≤ exp (c*z.re) := by
  obtain ⟨i,hi⟩ := heat_op_at (difference D G) z
  obtain ⟨j,hj⟩ := heat_op_at (difference A B) z
  let m := Classical.arbitrary (Layer W)
  have he := energy_lower (exterior W (difference D G) (difference A B))
    (E.mat - (exterior W D A).mat) (by
      rw [exterior_diff,sub_add_sub_cancel' ]
      exact sub_nonneg.mpr h) ((i,j),m)
  change -_ ≤ (difference D G).E i + (difference A B).E j + 0 at he
  refine (mul_le_mul hi hj (opNorm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith

end Net
end JointAreaLaws
