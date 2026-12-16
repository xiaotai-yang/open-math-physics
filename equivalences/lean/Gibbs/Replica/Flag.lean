import Gibbs.Contraction.Joint

/-! # An equal mixture as a Gibbs state with one extra qubit -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

open Contraction.Flag

def split (μ : Type*) : μ × Bool ≃ μ ⊕ μ where
  toFun x := if x.2 then .inr x.1 else .inl x.1
  invFun := Sum.elim (fun x => (x,false)) (fun x => (x,true))
  left_inv := by rintro ⟨x,_|_⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

def diag (X Y : Op μ) := renameOp (split μ) (both X Y)

lemma diag_left (X : Op μ) : diag X X = leftOp μ Bool X := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  change both X X (split μ (a,u)) (split μ (b,v)) = X a b * (1 : Op Bool) u v
  cases u <;> cases v <;> simp [split,both]

lemma diag_add (X Y Z W : Op μ) :
    diag X Y + diag Z W = diag (X+Z) (Y+W) := by
  rw [diag,diag,←map_add,both_add]
  rfl

lemma diag_mul (X Y Z W : Op μ) :
    diag X Y * diag Z W = diag (X*Z) (Y*W) := by
  rw [diag,diag,←map_mul,both_mul]
  rfl

lemma diag_herm (h : X.IsHermitian) (k : Y.IsHermitian) : (diag X Y).IsHermitian := by
  apply embed_hermitian
  rw [Matrix.IsHermitian,both_star,h.eq,k.eq]

abbrev sign (μ : Type*) [Fintype μ] [DecidableEq μ] := diag (1:Op μ) (-1)

lemma sign_bound [Nonempty μ] : ‖sign μ‖ ≤ 1 :=
  (embed_norm _ _).trans (mark_bound (μ:=μ) (κ:=μ))

def joint [Nonempty μ] (D E : Energy μ) := (combine D E).relabel (split μ)

lemma joint_mat [Nonempty μ] (D E : Energy μ) : (joint D E).mat = diag (offset D) (offset E) := by
  rw [joint,Energy.relabel_mat,combine_mat]
  rfl

lemma signed [Nonempty μ] (D E : Energy μ) (X : Op μ) :
    (joint D E).gibbs.mean (sign μ * leftOp μ Bool X) =
      (D.gibbs.mean X - E.gibbs.mean X)/2 := by
  rw [←diag_left,sign,diag_mul,one_mul,neg_mul,one_mul,joint,Energy.relabel_gibbs,diag]
  apply ((combine D E).gibbs.relabel_mean (split μ) (both X (-X))).trans
  rw [State.mean,combine_gibbs,both_mul,both_trace,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_neg,trace_smul,trace_smul,trace_neg,
    smul_eq_mul,smul_eq_mul,State.mean,State.mean]
  ring

end Gibbs.Replica
