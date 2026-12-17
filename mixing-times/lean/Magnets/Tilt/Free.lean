import Magnets.Tilt.Cost

/-! # A variational estimate whose error only sees noncommuting summands -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


lemma Tilt.moved (h : Tilt ρ F z ω) (u : G*F=1)
    (e : (z:ℂ) • τ.mat = ρ.eval sqrt * (F*F) * ρ.eval sqrt)
    (k : Commute (ρ.eval sqrt) H) :
    ω.mean (F*H*G) = τ.mean H := by
  apply mul_left_cancel₀ (show (z:ℂ) ≠ 0 by exact_mod_cast h.pos.ne')
  rw [h.mean,Matrix.mul_assoc F _ F,Matrix.mul_assoc _ G F,u,Matrix.mul_one,←Matrix.mul_assoc,
    ←smul_eq_mul (z:ℂ),State.mean,State.mean,←trace_smul,←Matrix.smul_mul,e,
    Matrix.mul_assoc _ (ρ.eval sqrt) H,k.eq,trace_mul_cycle' _ H (ρ.eval sqrt),
    ← Matrix.mul_assoc (ρ.eval sqrt) _ H,←Matrix.mul_assoc (ρ.eval sqrt) _ (F*F),ρ.sqrt_square]
  simp only [Matrix.mul_assoc]

def excess (ω : State μ) (F G H : Op μ) :=
  (ω.mean H).re - (ω.mean (F*H*G)).re

variable [Nonempty μ]

theorem Tilt.cost (h : Tilt D.gibbs F z ω) (u : G*F=1) (y : ‖F‖ ≤ 1) :
    ω.entropy D.gibbs ≤ -log z + excess ω F G D.mat := by
  obtain ⟨τ,e,r⟩ := h.dual
  have v := h.dual_cost D.faithful y e
  rw [excess,h.moved u e (self_energy D),Energy.entropy_formula]
  rw [Energy.entropy_formula,r] at v
  linarith

theorem trial (ω σ : State μ) (D : Energy μ) :
    (ω.mean D.mat).re - (σ.mean D.mat).re ≤
    ω.entropy D.gibbs + (σ.negEntropy-ω.negEntropy) := by
  have k := σ.entropy_nonneg _ D.faithful
  rw [Energy.entropy_formula] at k ⊢
  linarith

end Chiral
end Magnets
