import Gibbs.Axes.Replace

/-! # A volume-independent implication from any suitable approximating Pauli family -/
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

variable {v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ} {P : Λ → Axis → Op (Bits Λ)}

def Accurate (P : Λ → Axis → Op (Bits Λ)) (q : ℕ) :=
  ∀ z : Λ, ∀ j, Tiny (Layout.data d) z.val (d+q+2) (tol d q)
    (row Λ (onsite Λ (z,j)) - row Λ (P z j)) ∧
    Tiny (Layout.data d) z.val (d+q+2) (tol d q)
      (col Λ (onsite Λ (z,j))ᵀ - col Λ (P z j)ᵀ)

def Checked (H : Op μ) (v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ) (P : Λ → Axis → Op (Bits Λ))
    (x : Site d) (q : ℕ) (K : ℝ) :=
  ∀ z : Λ, ∀ j, size H (v (row Λ (P z j))) ≤ K*width x z.val^q ∧
    size H (v (col Λ (P z j)ᵀ)) ≤ K*width x z.val^q

theorem recover [Nonempty μ] (a : Accurate P q) (h : Checked H v P x q K) (k : 0 ≤ K) :
    Bare H v x q (2*K) := by
  apply descent k
  intro b p t z j
  refine ⟨replace p t (a z j).1 (h z j).1,?_⟩
  have y := replace p t (a z j).2 (h z j).2
  rcases transpose z j with u|u
  · rwa [u] at y
  rwa [u,map_neg,map_neg,neg_size] at y

end Gibbs.Axes
