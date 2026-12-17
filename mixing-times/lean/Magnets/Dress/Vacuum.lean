import Magnets.Dress.Estimates

/-! # Fourth-order accuracy on the joint vacuum -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}

namespace Dress
variable (p : Algebra H V W P L B C) (g : Size v H V W P L B C δ m)


lemma norm_adj {a : ℝ} (h : ‖A‖ ≤ a) : ‖Aᴴ‖ ≤ a := by
  rw [l2_opNorm_conjTranspose];exact h

lemma norm_plus {a b : ℝ} (p : ‖A‖ ≤ a) (q : ‖B‖ ≤ b) : ‖A+B‖ ≤ a+b :=
  (norm_add_le A B).trans (add_le_add p q)

lemma norm_minus {a b : ℝ} (p : ‖A‖ ≤ a) (q : ‖B‖ ≤ b) : ‖A-B‖ ≤ a+b :=
  (norm_sub_le A B).trans (add_le_add p q)

include p g
lemma Size.core : ‖P * residual v H V W B C δ * P‖ ≤ 10*m^3*δ^4 := by
  rw [p.compressed]
  dsimp only
  have e : ‖(δ:ℂ)^4 • (P*L*W*L*P)‖ ≤ δ^4*(m*m*m) := by
    rw [norm_power g.pos]
    exact mul_le_mul_of_nonneg_left ((trim p.proj _).trans
      (norm_chain (norm_chain ((shave p.proj _).trans g.l) g.second) g.l))
      (by positivity)
  exact (norm_plus (norm_plus (norm_plus (norm_chain (norm_adj g.miss) (g.act p))
    (norm_chain (norm_adj (g.act p)) g.miss))
    (norm_chain (norm_chain (norm_adj g.miss) g.total) g.miss)) e).trans_eq (by ring)

end Dress
end Chiral
end Magnets
