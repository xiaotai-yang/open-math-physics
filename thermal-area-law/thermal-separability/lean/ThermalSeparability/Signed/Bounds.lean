import ThermalSeparability.Separable.Repair

/-! Trace-norm estimates using simultaneous positive majorants. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
def Covers (S X : Op A) : Prop := X ≤ S ∧ -X ≤ S

omit [Fintype A] [DecidableEq A] in
theorem Covers.plus {S X : Op A} (h : Covers S X) : (S+X).PosSemidef := by
  simpa only [sub_neg_eq_add] using Matrix.le_iff.mp h.2

omit [Fintype A] [DecidableEq A] in
theorem Covers.minus {S X : Op A} (h : Covers S X) : (S-X).PosSemidef :=
  Matrix.le_iff.mp h.1

theorem Covers.trace {S X : Op A} (h : Covers S X) :
    trNorm X ≤ S.trace.re := by
  have he := trNorm_add_le (S+X) (-(S-X))
  have h₁ : trNorm (-(S-X)) = trNorm (S-X) := by
    simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul] using tr_smul (-1) (S-X)
  rw [h₁, trNorm_of_posSemidef h.plus, trNorm_of_posSemidef h.minus,trace_add,
    trace_sub, Complex.add_re,Complex.sub_re,show S+X + -(S-X) = (2:ℂ) • X by
      rw [two_smul];abel,tr_smul,show ‖(2:ℂ)‖ = 2 by norm_num] at he
  linarith

theorem abs_cover {X : Op A} (h : X.IsHermitian) : Covers (matAbs X) X := abs_dominates h

omit [DecidableEq A] [DecidableEq B] in
theorem cover_sandwich {S X : Op A} (h : Covers S X) (P : Matrix A B ℂ) :
    Covers (Pᴴ * S * P) (Pᴴ * X * P) := by
  constructor
  · rw [Matrix.le_iff]
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.minus.conjTranspose_mul_mul_same P
  · rw [Matrix.le_iff, sub_neg_eq_add]
    simpa only [Matrix.mul_add, Matrix.add_mul] using h.plus.conjTranspose_mul_mul_same P

omit [DecidableEq A] in
theorem trace_product_nonneg {X Y : Op A} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (trace (X * Y)).re := by
  classical
  obtain ⟨K,hK⟩ := psd_gram hY
  rw [←hK,←Matrix.mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem trace_against_unit {X Y : Op A} (hX : X.PosSemidef) (hY : Y ≤ 1) :
    (trace (X * Y)).re ≤ X.trace.re := by
  have h := trace_product_nonneg hX (Matrix.le_iff.mp hY)
  rwa [Matrix.mul_sub,mul_one,trace_sub,Complex.sub_re,sub_nonneg] at h

theorem compress_contraction {U : Matrix A B ℂ} (hu : U * Uᴴ ≤ 1) {X : Op A}
    (h : X.IsHermitian) : trNorm (Uᴴ * X * U) ≤ trNorm X := by
  apply (cover_sandwich (abs_cover h) U).trace.trans
  rw [trace_mul_comm,←Matrix.mul_assoc,trace_mul_comm]
  exact (trace_against_unit (matAbs_posSemidef X) hu).trans_eq
    (by rw [←trNorm_eq_trace_matAbs,Complex.ofReal_re])

theorem ptr_trace_bound {X : Op (A × B)} (h : X.IsHermitian) :
    trNorm (matPtrace1 X) ≤ trNorm X := by
  have ha := abs_cover h
  have he : Covers (matPtrace1 (matAbs X)) (matPtrace1 X) := by
    constructor
    · rw [Matrix.le_iff, ← ptr_sub];exact posSemidef_matPtrace1 ha.minus
    · rw [Matrix.le_iff,sub_neg_eq_add,← matPtrace1_add];exact posSemidef_matPtrace1 ha.plus
  exact he.trace.trans_eq (by rw [trace_matPtrace1,←trNorm_eq_trace_matAbs,Complex.ofReal_re])

theorem ptr2_trace_bound {X : Op (A × B)} (h : X.IsHermitian) :
    trNorm (matPtrace2 X) ≤ trNorm X := by
  have h' : (X.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)).IsHermitian :=
    h.submatrix _
  exact (ptr_trace_bound h').trans_eq (by rw [←sx_one,sx_relabel,sx_one])

theorem unit_diagonal {U : Matrix A B ℂ} (h : Uᴴ * U ≤ 1) : U * Uᴴ ≤ 1 := by
  let X := U * Uᴴ
  have he : Xᴴ = X := by simp [X]
  have h1 := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same U
  have h2 : (X-X*X).PosSemidef := by
    simpa only [X,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one, Matrix.mul_assoc] using h1
  have h3 := posSemidef_conjTranspose_mul_self (1-X)
  rw [conjTranspose_sub,conjTranspose_one,he, Matrix.sub_mul,one_mul,Matrix.mul_sub X,mul_one] at h3
  have ht := h3.add h2
  rw [sub_add_cancel] at ht
  exact Matrix.le_iff.mpr ht

end ThermalSeparability
