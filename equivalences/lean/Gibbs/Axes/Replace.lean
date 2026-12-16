import Gibbs.Axes.Descent

/-! # Recovering an unfiltered commutator from a small spatial moment -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

def tol (d q : ℕ) := (2*cost d q)⁻¹

lemma tol_pos (d q : ℕ) : 0 < tol d q :=
  inv_pos.mpr (mul_pos zero_lt_two (cost_strict _ _))

variable {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ}

lemma replace [Nonempty μ] {A B : Op (Rep Λ)} (p : 0 ≤ b) (k : Bare H v x q b)
    (e : Tiny (Layout.data d) y (d+q+2) (tol d q) (A-B))
    (h : size H (v B) ≤ K*width x y ^ q) :
    size H (v A) ≤ (K+b/2)*width x y ^ q := by
  have g := k.quasi p e
  rw [map_sub] at g
  apply (triangle H (v A) (v B)).trans
  apply (add_le_add h g).trans_eq
  have l := cost_strict d q
  rw [tol]
  field_simp

lemma neg_size (H A : Op μ) : size H (-A) = size H A := by
  rw [size,size,mul_neg,neg_mul,←neg_sub',norm_neg]

lemma transpose (z : Λ) (j : Axis) :
    (onsite Λ (z,j))ᵀ = onsite Λ (z,j) ∨ (onsite Λ (z,j))ᵀ = -onsite Λ (z,j) := by
  have u : Alignment.RealForm (atSite z) := (Alignment.RealForm.localOp _).comp
    (Alignment.RealForm.rename _)
  change (atSite z (pauli j))ᵀ = atSite z (pauli j) ∨ (atSite z (pauli j))ᵀ = -atSite z (pauli j)
  rw [←u,←map_neg]
  have l : (pauli j)ᵀ = pauli j ∨ (pauli j)ᵀ = -pauli j := by
    fin_cases j
    · left;ext x y : 1;cases x <;> cases y <;> simp [pauli]
    · right;ext x y : 1;cases x <;> cases y <;> simp [pauli]
    left;ext x y : 1;cases x <;> cases y <;> simp [pauli]
  exact l.imp (congrArg _) (congrArg _)

end Gibbs.Axes
