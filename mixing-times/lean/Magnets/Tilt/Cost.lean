import Magnets.Tilt.Exchange

/-! # The entropy cost of a contraction applied to a Gibbs state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


lemma self_energy (D : Energy μ) [Nonempty μ] :
    Commute (D.gibbs.eval sqrt) D.mat := by
  change _ * D.mat = D.mat * _
  rw [Energy.mat]
  let ρ := D.gibbs
  have a : ρ.U = D.U := rfl
  rw [State.eval]
  change ρ.U * _ * ρ.Uᴴ * (D.U * _ * D.Uᴴ) = (D.U * _ * D.Uᴴ) * (ρ.U * _ * ρ.Uᴴ)
  simp only [a,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc D.Uᴴ,D.star_mul_U,Matrix.one_mul,←Matrix.mul_assoc D.Uᴴ,D.star_mul_U,
    Matrix.one_mul,←Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,
    ←Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal]
  simp [mul_comm]

lemma dual_trace (k : ρ.Faithful) (e : (z:ℂ) • τ.mat = ρ.eval sqrt * A * ρ.eval sqrt) :
    (z:ℂ) * ((z:ℂ) * trace (τ.mat * τ.mat * ρ.eval Inv.inv)) = ρ.mean (A*A) := by
  rw [←smul_eq_mul,←smul_eq_mul,←trace_smul,←trace_smul,←Matrix.smul_mul,←Matrix.smul_mul,
    ←Matrix.smul_mul,←Matrix.mul_smul,e]
  let R := ρ.eval sqrt
  let B := ρ.eval Inv.inv
  change trace (R*A*R*(R*A*R)*B) = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm R]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc R B,show R*B*R = 1 from root_inverse k]
  simp only [Matrix.mul_one]
  rw [←Matrix.mul_assoc R R,show R*R=ρ.mat from ρ.sqrt_square,trace_mul_comm A,
    Matrix.mul_assoc,State.mean]

lemma fourth (h : Tilt ρ F z ω) (y : ‖F‖ ≤ 1) :
    (ρ.mean (F*F*(F*F))).re ≤ z := by
  have v := h.mean (F*F)
  rw [←Matrix.mul_assoc,Matrix.mul_assoc (F*F)] at v
  rw [←v,Complex.re_ofReal_mul]
  apply mul_le_of_le_one_right h.pos.le
  exact (Complex.re_le_norm _).trans ((ω.mean_bound _).trans
    ((norm_mul_le _ _).trans (mul_le_one₀ y (norm_nonneg _) y)))

lemma Tilt.dual_cost (h : Tilt ρ F z ω) (k : ρ.Faithful) (y : ‖F‖ ≤ 1)
    (e : (z:ℂ) • τ.mat = ρ.eval sqrt * (F*F) * ρ.eval sqrt) :
    τ.entropy ρ ≤ -log z := by
  apply entropy_second τ ρ k h.pos
  apply le_of_mul_le_mul_left _ h.pos
  rw [←Complex.re_ofReal_mul,←Complex.re_ofReal_mul,dual_trace k e,mul_one]
  exact fourth h y

end Chiral
end Magnets
