import Gibbs.Stack.Transport
import Gibbs.Contract.Bound

/-! # Polynomial approximation on balls, with a delayed cutoff -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cascade
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Sandwich Direct
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {A : Op μ} {F : Family d}
variable {W Y Z : Op (D.V Λ)} {N : ℕ}
  {f g : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ)}

def Accurate (D : Layout d) {Λ : Region d} (f : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ))
    (N p : ℕ) :=
  ∀ {x : Site d} {m : ℕ} {A : Op (D.V Λ)}, N ≤ m →
    Local D (hood_sub : each Λ (2*m) x ⊆ Λ) A →
      ∃ B, Local D (hood_sub : each Λ (2*(2*m)) x ⊆ Λ) B ∧
        ‖B-f A‖*(m:ℝ)^p ≤ ‖A‖

lemma approximate (v : Accurate D f N p) (t : Tiny D x q a W)
    (i : 1 ≤ N) (k : q ≤ p) (e : N ≤ m) (l : 2*m ≤ n) :
    ∃ Y, Local D (hood_sub : each Λ (2*n) x ⊆ Λ) Y ∧
      ‖Y-f W‖*(m:ℝ)^q ≤ 3*a := by
  obtain ⟨A,g,b,h⟩ := Moment.approximate t (i.trans e)
  obtain ⟨Y,y,o⟩ := v e g
  have z := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr (i.trans e)) k) (norm_nonneg _)).trans o
  have u : ‖f A-f W‖ ≤ ‖A-W‖ := by rw [←map_sub];exact embed_norm _ _
  refine ⟨Y,y.up (hood_mono (Nat.mul_le_mul_left 2 l)) _,?_⟩
  apply (mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (f A) (f W)).trans
    (add_le_add le_rfl u)) (by positivity : 0 ≤ (m:ℝ)^q)).trans
  rw [add_mul]
  linarith only [b,h,z]

end Gibbs.Cascade
