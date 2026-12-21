import ThermalSeparability.Columns.Transfer

/-! Keep the second label and the mirror of a whole prefix. A test
matrix unit on that label is pulled back exactly to a physical matrix
unit. No recovery of the discarded labels is needed. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

open MeasureTheory Powers
variable {V W : ℂ → I → Op X} {r t v : ℝ} {z : ℂ}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def readout (P : Powers.Site X) (M : Matrix ((A × A) × X) X ℂ) :
    Matrix (A × P.L) ((A × X) × P.R) ℂ :=
  Matrix.of fun i j => M ((j.1.1,i.1),j.1.2) (P.split (i.2,j.2))

def Emits (j : Op A →⋆ₐ[ℂ] Op X) (F : A × A → Op X) :=
  ∀ d b : A, ∑ a, (F (a,d))ᴴ * F (a,b) = j (Matrix.single d b 1)

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem readout_sub (P : Powers.Site X) (U V : Matrix ((A × A) × X) X ℂ) :
    readout P (U - V) = readout P U - readout P V := rfl

omit [DecidableEq X] [DecidableEq A] in
theorem readout_hs (P : Powers.Site X) (M : Matrix ((A × A) × X) X ℂ) :
    matHsNorm (readout P M) = matHsNorm M := by
  let e : (A × P.L) × ((A × X) × P.R) ≃ ((A × A) × X) × X :=
    { toFun := fun p => (((p.2.1.1,p.1.1),p.2.1.2),P.split (p.1.2,p.2.2))
      invFun := fun p => ((p.1.1.2,(P.split.symm p.2).1),((p.1.1.1,p.1.2),(P.split.symm p.2).2))
      left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩,t⟩;simp
      right_inv := by rintro ⟨⟨⟨a,b⟩,c⟩,t⟩;simp }
  unfold matHsNorm;rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using e.sum_comp fun p => ‖M p.1 p.2‖^2)

omit [DecidableEq X] [DecidableEq A] in
theorem readout_entry (P : Powers.Site X) (F : A × A → Op X) (i j : A × P.L) :
    gram (readout P (col F)) i j =
      restrictTo P.split (∑ a, (F (a,j.1))ᴴ * F (a,i.1)) j.2 i.2 := by
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,readout,col,
    of_apply,restrictTo,matPtrace2,submatrix_apply,Matrix.sum_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm];simp only [mul_comm]

theorem emits_amp (P : Powers.Site X) {F : A × A → Op X} {j : Op A →⋆ₐ[ℂ] Op X}
    (h : Emits j F) (ρ : State X) (x y : A × P.L) :
    gram (readout P (amp ρ F)) x y =
      restrictTo P.split ((ρ.eval sqrt)ᴴ * j (Matrix.single y.1 x.1 1) * ρ.eval sqrt) y.2 x.2 := by
  rw [amp,←col_mul,readout_entry,←h]
  simp only [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_sum,Matrix.sum_mul]

omit [DecidableEq A] in
theorem send_entry (hp : ρ.Faithful) (P : Powers.Site X) (D : A × A → Op P.L)
    (x y : A × P.L) :
    gram (readout P (send ρ P D)) x y = (∑ a, (D (a,y.1))ᴴ*D (a,x.1)) y.2 x.2 := by
  let c := invRoot (P.red ρ)
  have e (a b : Op P.L) :
      restrictTo P.split ((ρ.eval sqrt * P.inc (c*a))ᴴ * (ρ.eval sqrt * P.inc (c*b))) = aᴴ*b := by
    rw [conjTranspose_mul,root_star,←Matrix.mul_assoc,Matrix.mul_assoc _ (ρ.eval sqrt) (ρ.eval sqrt),
      root_sq,←embed_star,restrict_mul,restrict_mul',←P.red_mat,conjTranspose_mul]
    unfold c
    rw [invRoot_star]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (invRoot _),←Matrix.mul_assoc (invRoot _ * _),
      invRoot_cancel (P.faithful hp),one_mul]
  have hs (Y : A → Op X) :
      restrictTo P.split (∑ a, Y a) = ∑ a, restrictTo P.split (Y a) := by
    ext i j : 1
    simp only [restrictTo,matPtrace2,submatrix_apply,Matrix.sum_apply];exact sum_comm
  rw [send,rightAmp,readout_entry,hs]
  simp only [extend,←show c = invRoot _ from rfl,e]

theorem emits_recovery (hp : ρ.Faithful) {P : Powers.Site X} {F : A × A → Op X}
    {j : Op A →⋆ₐ[ℂ] Op P.L} (h : Emits j (localize P F)) (x y : A × P.L) :
    gram (readout P (recovery ρ P F)) x y =
      (((P.red ρ).eval sqrt)ᴴ * j (Matrix.single y.1 x.1 1) * (P.red ρ).eval sqrt) y.2 x.2 := by
  rw [recovery_eq,send_entry hp,←h]
  simp only [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_sum,Matrix.sum_mul]

theorem emits_local {P : Powers.Site X} {F : A × A → Op X}
    {j : Op A →⋆ₐ[ℂ] Op X} {u : Op A →⋆ₐ[ℂ] Op P.L}
    (h : Emits j F) (k : Within P F) (e : ∀ M, j M = P.inc (u M)) :
    Emits u (localize P F) := by
  intro a b
  have hh := h a b
  rw [e,←k.extend_local] at hh
  have hl := congrArg (pull P) hh
  simp only [extend,←embed_star,←map_mul,←map_sum,pull_inc] at hl
  exact hl

end ThermalSeparability.Columns
