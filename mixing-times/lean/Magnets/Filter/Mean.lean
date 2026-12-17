import Magnets.Filter.Distribution

/-! # How many edges remain satisfied after filtering? -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}


lemma selected_weight (k : Tilt ρ (c.gate W b) z ω) (s : Bits Λ) :
    prob ω s * exp (2*b*c.tally W s + log z) = prob ρ s := by
  have m := congrArg Complex.re (gate_diag k s)
  rw [Complex.re_ofReal_mul,Complex.re_mul_ofReal] at m
  change z*prob ω s = prob ρ s * _ at m
  rw [exp_add,exp_log k.pos,mul_comm (exp _) z,←mul_assoc,mul_comm _ z,m,
    mul_assoc,←exp_add,show -2*b*c.tally W s+2*b*c.tally W s=0 by ring,exp_zero,mul_one]

theorem satisfied_bound (k : Tilt ρ (c.gate W b) z ω) :
    2*b*satisfied ω c W ≤ -log z := by
  have u (s : Bits Λ) :
      2*b*(prob ω s*c.tally W s) + (log z+1)*prob ω s ≤ prob ρ s := by
    rw [←selected_weight k s]
    linarith only [mul_le_mul_of_nonneg_left
      (add_one_le_exp (2*b*c.tally W s+log z)) (prob_pos ω s)]
  have v := sum_le_sum (s:=univ) fun s _ => u s
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,prob_sum,prob_sum] at v
  unfold satisfied
  linarith only [v]

end Chiral
end Magnets
