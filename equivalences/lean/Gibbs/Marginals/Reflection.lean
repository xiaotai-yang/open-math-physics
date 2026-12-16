import Gibbs.Marginals.Conditional

/-! # The entropy lost from pinching is at most the missed information -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
variable {A : Op (Bits F)}

lemma invisible (h : Push (pinch (localOp w A)) ρ σ) (a : I ⊆ F) (x : Supported I A)
    (p : A*A=1) (u : U ⊆ Λ) (v : Disjoint I U) :
    H σ U = H ρ U := by
  obtain ⟨B,rfl⟩ := Central.support x a
  rw [entropy σ u,entropy ρ u]
  apply State.vonNeumann_congr
  apply State.mat_ext
  intro Y
  have r : localOp w (localOp a B) * localOp w (localOp a B) = 1 := by rw [←map_mul,p,map_one]
  have c : Commute (localOp u Y) (localOp w (localOp a B)) := by
    rw [localOp_trans]
    exact localOp_disjoint _ _ v.symm _ _
  rw [sub_test,sub_test,h,pinch_self r c]

lemma pinch_cost (h : Push (pinch (localOp w A)) ρ σ) (v : ρ.Faithful)
    (a : I ⊆ F) (x : Supported I A) (p : A*A=1) (y : A.IsHermitian) :
    (σ.vonNeumann - ρ.vonNeumann) -
      ((σ.onAlgebra (localOp w)).vonNeumann - (ρ.onAlgebra (localOp w)).vonNeumann)
      ≤ missed ρ I F Λ := by
  have k := (Radical.half (embed_hermitian _ y) h).faithful v
  have e := zero_le k a w
  rw [total,invisible h a x p (sdiff_subset.trans w) disjoint_sdiff,
    invisible h a x p sdiff_subset disjoint_sdiff,entropy σ w] at e
  rw [total,entropy ρ w]
  unfold sub at e ⊢
  linarith

theorem test (v : ρ.Faithful) (a : I ⊆ F) (w : F ⊆ Λ) (x : Supported I A)
    (p : A*A=1) (y : A.IsHermitian) (b : ‖A‖ ≤ 1)
    (e : 0 < ε) (l : ε ≤ 1/2) :
    shortfall ρ (localOp w) A ≤ 34*ε+(4/ε^2)*missed ρ I F Λ := by
  have t := pinch_reset (embed_hermitian (localOp w) y)
    (show localOp w A * localOp w A = 1 by rw [←map_mul,p,map_one])
  obtain ⟨σ,h⟩ := t.output ρ
  exact (Radical.reflected _ h v y p b e l).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pinch_cost h v a x p y) (by positivity)))

end Gibbs.Marginals
