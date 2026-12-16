import Gibbs.Axes.Ball

/-! # The summable error in one step of the commutator telescope -/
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

lemma two_steps {r v w : ℝ} {t : ℝ} (m : 1 ≤ t) (l : v*t^(p+2) ≤ a)
    (g : w*t^(p+2) ≤ a) (e : r ≤ v+w) (k : 0 ≤ K) (q : 0 ≤ a) :
    2 * (K*t^p)*r ≤ 8*K*a*(t⁻¹-(t+1)⁻¹) := by
  have t₀ : 0 < t := by linarith
  have p₀ : 0 ≤ t^(p+2) := by positivity
  have u : r*t^(p+2) ≤ 2*a := by
    apply (mul_le_mul_of_nonneg_right e p₀).trans
    rw [add_mul,two_mul]
    exact add_le_add l g
  calc
    _ = 2*K*(r*t^(p+2))*(t^2)⁻¹ := by rw [pow_add];field_simp
    _ ≤ 2*K*(2*a)*(t^2)⁻¹ := by gcongr
    _ = 8*K*a*((t^2)⁻¹/2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith

end Gibbs.Axes

