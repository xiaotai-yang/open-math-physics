import Gibbs.Remote.Decouple
import Gibbs.Contraction.Outside
import Gibbs.Static.CutGeometry

/-! # From vanishing covariances to a full joint-state estimate -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ τ : State μ} {e : Op ι →⋆ₐ[ℂ] Op μ}

def Independent (τ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ) : Prop :=
  ∀ X Y, (∀ B, Commute Y (e B)) → covariance τ (e X) Y = 0

lemma Independent.exact (v : Independent τ e) (A : Op μ) :
    τ.mean (reset e (τ.onAlgebra e) A) = τ.mean A := by
  rw [entries e A]
  simp only [reset_sum,sum_mean]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have c := entry_commutes e A i j
  rw [reset_product e _ _ c,State.mean_smul,State.onAlgebra_mean]
  exact (sub_eq_zero.mp (v _ _ c)).symm

lemma Independent.near {δ : ℝ} (v : Independent τ e)
    (h : ∀ X, ‖ρ.mean X - τ.mean X‖ ≤ δ * ‖X‖) (p : 0 ≤ δ) (A : Op μ) :
    ProductTest ρ e (τ.onAlgebra e) (2*δ) A := by
  letI := τ.has_index
  have u := (h (reset e (τ.onAlgebra e) A)).trans
    (mul_le_mul_of_nonneg_left (reset_norm _ _ _) p)
  rw [v.exact,norm_sub_rev] at u
  rw [ProductTest,two_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (τ.mean A) _).trans (add_le_add (h A) u)

end Remote
end Gibbs

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d}

lemma local_comp (i : I ⊆ U) (u : U ⊆ Λ) :
    (localOp u).comp (localOp i) = localOp (i.trans u) := by
  ext A : 1
  exact localOp_trans i u A

lemma sever_product (q : Q ⊆ H.sites) (u : U ⊆ H.sites) (i : I ⊆ U)
    (x : I ⊆ Q) (y : U \ I ⊆ H.sites \ Q) :
    Independent ((H.sever q).gibbs.onAlgebra (localOp u)) (localOp i) := by
  intro X Y h
  obtain ⟨Z,rfl⟩ := Contraction.on_complement i h
  rw [covariance,State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean,
    map_mul,localOp_trans,localOp_trans]
  exact H.sever_covariance q x y X Z

end Remote
end Gibbs
