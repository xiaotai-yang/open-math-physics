import Gibbs.Axes.Extend

/-! # Two geometric bounds for a weighted sum of one-site tests -/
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

lemma growth {z : Site d} (m : 1 ≤ n) (k : z ∈ each Λ (4*n) y) :
    width x z ^ q ≤ width x y ^ q * (9 * (n:ℝ)) ^ q := by
  have l := Weight.short (in_each.mp k).2
  have v : width y z ≤ 9 * (n:ℝ) := by
    unfold width
    exact_mod_cast (show sep y z + 3 ≤ 9*n by omega)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Weight.pos _ _).le ((Weight.mult x y z).trans
    (mul_le_mul_of_nonneg_left v (Weight.pos _ _).le)) _

lemma pop (m : 1 ≤ n) (Λ : Region d) (y : Site d) :
    ((each Λ (4*n) y).card:ℝ) ≤ (9 * (n:ℝ))^d := by
  apply (each_vol _ _ _).trans
  unfold vol
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show 1+2*(4*n) ≤ 9*n by omega)

def Bare (H : Op μ) (v : Op (Rep Λ) →⋆ₐ[ℂ] Op μ) (x : Site d) (q : ℕ) (b : ℝ) : Prop :=
  ∀ z : Λ, ∀ j, size H (v (row Λ (onsite Λ (z,j)))) ≤ b*width x z.val^q ∧
    size H (v (col Λ (onsite Λ (z,j)))) ≤ b*width x z.val^q

def nearCost (d q : ℕ) : ℝ := 6 * 9^(d+q)

def Ball (H : Op μ) {D : Layout d} (u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (y : Site d)
    (p : ℕ) (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Close u (hood_sub : each Λ (4*n) y ⊆ Λ) H (K * (n:ℝ)^p)

end Gibbs.Axes
