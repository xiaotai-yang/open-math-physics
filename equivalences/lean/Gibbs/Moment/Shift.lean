import Gibbs.Moment.Exponential

/-! # Center shifts cost a polynomial; exponential tails give bounded moments -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Moment
open Register Purity Alignment Double Remote Direct Sandwich

variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {A B U V : Op (D.V Λ)} {a b c C ε δ : ℝ}


lemma bounded (d p n : ℕ) (h : 0 ≤ C) (q : 0 < c) (w : 0 ≤ b) :
    ∃ K > 0, ∀ {D : Layout d} {Λ : Region d} {x : Site d} {A : Op (D.V Λ)},
      Tail D x n C c A → ‖A‖ ≤ b → Tiny D x p K A := by
  obtain ⟨r,v,z,t⟩ := threshold d p n h q zero_lt_one
  have o : 0 ≤ b*(r:ℝ)^p := by positivity
  refine ⟨b*(r:ℝ)^p+1,by positivity,?_⟩
  intro D Λ x A g y
  apply tiny v ((mul_le_mul_of_nonneg_right y (by positivity)).trans (le_add_of_nonneg_right zero_le_one))
  intro m k
  obtain ⟨Z,a,u⟩ := g m (z.trans k)
  exact ⟨Z,a,(mul_le_mul_of_nonneg_right u (by positivity)).trans
    ((t m k).trans (le_add_of_nonneg_left o))⟩

lemma move (h : Tiny D y p a A) (g : Near n x y) :
    Tiny D x p (a*((n+3:ℕ):ℝ)^p) A := by
  apply tiny (show 1 ≤ n+3 by omega) (mul_le_mul_of_nonneg_right h.1 (by positivity))
  intro r i
  obtain ⟨Z,z,t⟩ := h.2 (r/2) (by omega)
  have q : each Λ (2*(r/2)) y ⊆ each Λ (2*r) x := by
    intro v l
    exact in_each.mpr ⟨(in_each.mp l).1,(g.trans (in_each.mp l).2).mono (by omega)⟩
  have l : (r:ℝ) ≤ ((r/2:ℕ):ℝ)*((n+3:ℕ):ℝ) := by
    exact_mod_cast (show r ≤ r/2*(n+3) from le_trans (show r ≤ r/2*3 by omega)
      (Nat.mul_le_mul_left _ (by omega)))
  refine ⟨Z,z.up q hood_sub,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l p)
    (norm_nonneg _)).trans
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right t (by positivity)

end Gibbs.Moment
