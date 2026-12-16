import Gibbs.Marginals.Linear

/-! # Every Hermitian contraction on a cell obeys the same local entropy estimate -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
variable {A : Op (Bits F)}

/-- The parameter ε is chosen before any of the states or support sizes.
For small missed information I, choosing ε equal to its cube root gives
38 times that cube root. -/
theorem local_deficit (v : ρ.Faithful) (a : I ⊆ F) (w : F ⊆ Λ) (x : Supported I A)
    (y : A.IsHermitian) (b : ‖A‖ ≤ 1) (e : 0 < ε) (l : ε ≤ 1/2) :
    shortfall ρ (localOp w) A ≤ 34*ε+(4/ε^2)*missed ρ I F Λ := by
  let L := (support ρ (localOp w) A).comp
    ((localOp a).toAlgHom.restrictScalars ℝ).toLinearMap
  obtain ⟨B,h⟩ := Central.support x a
  have k : (localOp a B).IsHermitian := by rwa [h]
  obtain ⟨P,t,r,u,g⟩ := extreme L (hermitian_of _ k) ((norm_of _ k).trans (h ▸ b))
  have c : support ρ (localOp w) A A ≤ support ρ (localOp w) A (localOp a P) := by
    change support ρ (localOp w) A (localOp a B) ≤ support ρ (localOp w) A (localOp a P) at g
    rwa [h] at g
  have j := embed_hermitian (localOp a) t
  have n := (embed_norm (localOp a) P).trans u
  exact (convex v y j b n c).trans (test v a w (Supported.of_local a P)
    (by rw [←map_mul,r,map_one]) j n e l)

theorem threshold (v : ρ.Faithful) (a : I ⊆ F) (w : F ⊆ Λ) (x : Supported I A)
    (y : A.IsHermitian) (b : ‖A‖ ≤ 1) (e : 0 < ε) (l : ε ≤ 1/2)
    (z : missed ρ I F Λ ≤ ε^3) :
    shortfall ρ (localOp w) A ≤ 38*ε := by
  apply (local_deficit v a w x y b e l).trans
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left z (by positivity))).trans_eq
    (by field_simp;ring)

end Gibbs.Marginals
