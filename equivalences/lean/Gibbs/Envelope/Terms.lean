import Gibbs.Envelope.Correction

/-! # Retaining one letter or one residual from the correction -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

omit [DecidableEq κ] in
lemma Adjust.pd (h : Adjust C D w Y B G) (u : (Y*Yᴴ+B).PosDef) :
    (Y*Yᴴ+G).PosDef := by
  have e := u.add_posSemidef (Matrix.le_iff.mp h.lower)
  rwa [add_assoc,add_sub_cancel] at e

omit [DecidableEq κ] in
lemma Adjust.pos (h : Adjust C D w Y B G) : 0 ≤ Y*Yᴴ + G :=
  add_nonneg (posSemidef_self_mul_conjTranspose Y).nonneg (h.base.trans h.lower)

omit [DecidableEq κ] in
lemma Adjust.res (h : Adjust C D w Y B G) (k : ∀ i, 0 ≤ w i) (i : ι) :
    (w i:ℂ) • (dif C D Y i * (dif C D Y i)ᴴ) ≤ Y*Yᴴ+G := by
  apply le_trans _ (h.defect_le.trans (le_add_of_nonneg_left
    (posSemidef_self_mul_conjTranspose Y).nonneg))
  exact single_le_sum (f := fun i => (w i:ℂ) • (dif C D Y i * (dif C D Y i)ᴴ))
    (fun j _ => scale (k j) (posSemidef_self_mul_conjTranspose _).nonneg) (mem_univ i)

omit [DecidableEq κ] in
lemma Adjust.test (h : Adjust C D w Y B G) (k : ∀ i, 0 ≤ w i) (i : ι) :
    (w i:ℂ) • (C i * (Y*Yᴴ+G) * (C i)ᴴ) ≤ Y*Yᴴ+G := by
  apply le_trans _ h.stable
  rw [apply_map]
  exact single_le_sum (f := fun i => (w i:ℂ) • (C i * (Y*Yᴴ+G) * (C i)ᴴ))
    (fun j _ => scale (k j)
      ((Matrix.nonneg_iff_posSemidef.mp h.pos).mul_mul_conjTranspose_same _).nonneg)
    (mem_univ i)

end Gibbs.Envelope
