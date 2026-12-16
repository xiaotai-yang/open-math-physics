import Gibbs.Moment.Tensor

/-! # A cutoff independent of system size -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Moment
open Register Purity Alignment Double Remote Direct Sandwich

variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {A B U V : Op (D.V Λ)} {a b c C ε δ : ℝ}


open Filter

def Tail (D : Layout d) {Λ : Region d} (x : Site d) (n : ℕ) (C c : ℝ) (A : Op (D.V Λ)) :=
  ∀ r : ℕ, n ≤ r → ∃ U, Local D (hood_sub : each Λ (2*r) x ⊆ Λ) U ∧
    ‖U-A‖ ≤ C * exp (-c*(r:ℝ))

lemma threshold (d p n : ℕ) (h : 0 ≤ C) (q : 0 < c) (e : 0 < ε) :
    ∃ r : ℕ, 1 ≤ r ∧ n ≤ r ∧ ∀ m : ℕ, r ≤ m →
      (C*exp (-c*(m:ℝ))) * (m:ℝ)^p ≤ ε := by
  obtain ⟨R,t⟩ := eventually_atTop.mp
    (poly_profile d p (show 0 < C+1 by linarith) q e)
  refine ⟨R+n+1,by omega,by omega,fun m k => ?_⟩
  rw [mul_right_comm]
  apply le_trans _ (t m (by omega))
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (from_exp d q le_rfl (by omega)) (exp_pos _).le (by positivity)

lemma small (d p n : ℕ) (h : 0 ≤ C) (q : 0 < c) (e : 0 < ε) :
    ∃ δ > 0, ∀ {D : Layout d} {Λ : Region d} {x : Site d} {A : Op (D.V Λ)},
      Tail D x n C c A → ‖A‖ ≤ δ → Tiny D x p ε A := by
  obtain ⟨r,v,z,t⟩ := threshold d p n h q e
  have w : 0 < (r:ℝ)^p := pow_pos (by exact_mod_cast (show 0 < r by omega)) _
  refine ⟨ε/(r:ℝ)^p,div_pos e w,?_⟩
  intro D Λ x A g y
  apply tiny v ((le_div_iff₀ w).mp y)
  intro m k
  obtain ⟨Z,a,u⟩ := g m (z.trans k)
  exact ⟨Z,a,(mul_le_mul_of_nonneg_right u (by positivity)).trans (t m k)⟩

end Gibbs.Moment
