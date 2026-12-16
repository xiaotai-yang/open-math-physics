import Gibbs.Trim.Local

/-! # A norm bound and a strict comparison by trace -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}

def mass (X : Op μ) := X.trace.re

omit [DecidableEq μ] in
lemma mass_cont : Continuous (mass (μ := μ)) :=
  Complex.continuous_re.comp (Matrix.traceLinearMap μ ℂ ℂ).toContinuousLinearMap.continuous

omit [DecidableEq μ] in
lemma nonneg (p : 0 ≤ X) : 0 ≤ mass X :=
  (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp p).trace_nonneg).1

omit [DecidableEq μ] in
lemma add (X Z : Op μ) : mass (X+Z) = mass X+mass Z := by
  rw [mass,mass,mass,trace_add,Complex.add_re]

omit [DecidableEq μ] in
lemma sub (X Z : Op μ) : mass (X-Z) = mass X-mass Z := by
  rw [mass,mass,mass,trace_sub,Complex.sub_re]

lemma norm_bound (p : 0 ≤ X) : ‖X‖ ≤ mass X := by
  have a := Matrix.nonneg_iff_posSemidef.mp p
  let D := Energy.ofHermitian X a.isHermitian
  have e : D.mat = X := Energy.ofHermitian_mat _ _
  have h : (D.toBasis X).PosSemidef := a.conjTranspose_mul_mul_same _
  have z := nonneg p
  rw [←D.toBasis_norm,←e,Energy.toBasis_mat,l2_opNorm_diagonal,e]
  rw [pi_norm_le_iff_of_nonneg z]
  intro i
  have v (j : μ) : 0 ≤ (D.E j:ℂ) := by
    have q := h.diag_nonneg (i := j)
    rw [←e,Energy.toBasis_mat,diagonal_apply_eq] at q
    exact q
  rw [Contraction.pos_norm (v i),mass,←D.trace_toBasis,←e,Energy.toBasis_mat,trace_diagonal,
    Complex.re_sum]
  exact single_le_sum (f := fun j => (D.E j:ℂ).re) (fun j _ => (Complex.nonneg_iff.mp (v j)).1)
    (mem_univ i)

lemma eq_of_mass (k : X ≤ Z) (e : mass Z ≤ mass X) : Z = X := by
  have u := norm_bound (sub_nonneg.mpr k)
  rw [sub] at u
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (u.trans (sub_nonpos.mpr e)))

end Gibbs.Envelope
