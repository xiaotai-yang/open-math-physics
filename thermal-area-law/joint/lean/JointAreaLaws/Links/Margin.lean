import JointAreaLaws.Links.Thermal
import JointAreaLaws.Links.Bundle

/-! Partial traces and entropy when we expose the next path. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Equiv CkgGap
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]

def lastOut (X : Type) (e : Y × Z ≃ U) :=
  (prodAssoc X Y Z).trans (prodCongr (Equiv.refl X) e)

theorem first_rest (e : Y × Z ≃ U) (ρ : State (X × U)) :
    (left (left (ρ.relabel (lastOut X e)))).mat = (left ρ).mat := by
  simp only [left_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace2,submatrix_apply]
  conv_rhs => rw [← e.sum_comp,Fintype.sum_prod_type]
  rfl

theorem middle_rest (e : Y × Z ≃ U) (ρ : State (X × U)) :
    (right (left (ρ.relabel (lastOut X e)))).mat = (left ((right ρ).relabel e)).mat := by
  simp only [left_mat,right_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace1,matPtrace2,submatrix_apply]
  rw [sum_comm]
  rfl

theorem final_rest (e : Y × Z ≃ U) (ρ : State (X × U)) :
    (right (ρ.relabel (lastOut X e))).mat = (right ((right ρ).relabel e)).mat := by
  simp only [right_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace1,submatrix_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem extra_bound [Nonempty Y] [Nonempty Z] (e : Y × Z ≃ U) (ρ : State (X × U)) :
    S (right ρ) ≤ S (right (left (ρ.relabel (lastOut X e)))) +
      S (right (ρ.relabel (lastOut X e))) := by
  have h := subadditivity ((right ρ).relabel e)
  rw [S_relabel,← S_congr (middle_rest e ρ),← S_congr (final_rest e ρ)] at h
  exact h

theorem relabel_entropy [Nonempty X] [Nonempty Y] (ρ : State X) (E : Energy X) (e : Y ≃ X) :
    (ρ.relabel e).entropy (E.relabel e).gibbs = ρ.entropy E.gibbs := by
  have hs : (ρ.relabel e).negEntropy = ρ.negEntropy := neg_injective (S_relabel ρ e)
  rw [Energy.entropy_formula,Energy.entropy_formula,Energy.relabel_mat,Energy.relabel_Z,
    State.relabel_mean,hs]

variable [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U]

theorem add_path (e : Y × Z ≃ U) (K : Energy X) (D : Energy (X × Y))
    (E : Energy (X × U)) {a b : ℝ}
    (h : ∀ ρ : State (X × Y), (left ρ).entropy K.gibbs + S (right ρ) ≤ ρ.entropy D.gibbs + a)
    (h' : ∀ ρ : State ((X × Y) × Z), (left ρ).entropy D.gibbs + S (right ρ) ≤
        ρ.entropy (E.relabel (lastOut X e)).gibbs + b)
    (ρ : State (X × U)) :
    (left ρ).entropy K.gibbs + S (right ρ) ≤ ρ.entropy E.gibbs + (b+a) := by
  have he := h' (ρ.relabel (lastOut X e))
  rw [relabel_entropy] at he
  have hi := h (left (ρ.relabel (lastOut X e)))
  rw [State.entropy_congr (first_rest e ρ) (rfl : K.gibbs.mat = K.gibbs.mat)] at hi
  linarith [extra_bound e ρ]

theorem empty_paths [Subsingleton Y] (K : Energy X) :
    ∃ E : Energy (X × Y),E.mat = leftOp X Y K.mat ∧
      ∀ ρ : State (X × Y), (left ρ).entropy K.gibbs + S (right ρ) ≤ ρ.entropy E.gibbs + 0 := by
  let R : Energy Y := ⟨1,one_mem _,fun _ => 0⟩
  have hm : R.mat = 0 := by simp [R,Energy.mat]
  have hz : R.Z = 1 := by
    letI : Unique Y := ⟨⟨Classical.arbitrary Y⟩,fun _ => Subsingleton.elim _ _⟩
    simp [R,Energy.Z]
  have hK : (K.pair R).mat = K.mat ⊗ₖ (1:Op Y) := by rw [Energy.pair_mat,hm];simp
  refine ⟨K.pair R,hK,fun ρ => ?_⟩
  have h := Decode.entropy_upper (right ρ) R
  rw [hm,hz,log_one,show (right ρ).mean 0 = 0 by simp [State.mean],Complex.zero_re] at h
  rw [Energy.entropy_formula,Energy.entropy_formula,hK,Energy.pair_Z,hz,mul_one,← left_mean]
  have hs := subadditivity ρ
  unfold S at *
  linarith

end JointAreaLaws.Wire
