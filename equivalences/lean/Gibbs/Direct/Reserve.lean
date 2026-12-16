import Gibbs.Direct.Envelope

/-! # Summing the polynomially weighted tails by a reciprocal difference -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

def negReciprocal (r : ℕ) := -(1/((r:ℝ)+1))

lemma negReciprocal_step {x : ℝ} (h : x*((r:ℝ)+1)*(r+2) ≤ 1) : x ≤ negReciprocal (r+1) - negReciprocal r := by
  have t : 0 < (r:ℝ)+1 := by positivity
  have u : 0 < (r:ℝ)+2 := by positivity
  rw [negReciprocal,negReciprocal,Nat.cast_add,Nat.cast_one,show (r:ℝ)+1+1 = r+2 by ring]
  apply (mul_le_mul_iff_left₀ t).mp
  apply (mul_le_mul_iff_left₀ u).mp
  apply h.trans
  exact le_of_eq (by field_simp; ring)

lemma shell_cost (d : ℕ) (q : 0 < a) :
    ∀ᶠ r : ℕ in atTop, 8*envelope d a r*vol d (r+1) ≤ negReciprocal (r+1) - negReciprocal r := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (poly_profile d (d+2)
    (show (0:ℝ) < 8*13^d*7^2 by positivity) q zero_lt_one)
  filter_upwards [eventually_ge_atTop (3*N+3)] with r p
  let u := r/3
  have x : (r:ℝ)+1 ≤ 7*u := by exact_mod_cast (show r+1 ≤ 7*u by unfold u; omega)
  have y : (r:ℝ)+2 ≤ 7*u := by exact_mod_cast (show r+2 ≤ 7*u by unfold u; omega)
  have v : vol d (r+1) ≤ (13*(u:ℝ))^d := by
    unfold vol
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show 1+2*(r+1) ≤ 13*u by unfold u; omega)
  have m : 0 < envelope d a r := exp_pos _
  apply negReciprocal_step
  calc
    _ ≤ 8*envelope d a r*(13*(u:ℝ))^d*(7*u)*(7*u) := by gcongr
    _ = 8*13^d*7^2*(u:ℝ)^(d+2)*exp (-a*(u:ℝ)^power d) := by
      unfold envelope
      rw [mul_pow,pow_add]
      unfold u
      ring
    _ ≤ 1 := h u (by unfold u; omega)

end Direct
end Gibbs
