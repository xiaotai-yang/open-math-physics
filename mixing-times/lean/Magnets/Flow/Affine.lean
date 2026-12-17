import Magnets.Flow.Measure

/-! # A pulse changes each unnormalized expectation affinely -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {ι : Type} [DecidableEq ι] {Λ S T U : Finset ι}
  {i j k x y : Λ} {A B G H P Q K M : Op (Bits Λ)} {s : ι → ℝ}
  {p q : Direction} {ρ : State (Bits Λ)}

def shifted (A K : Op (Bits Λ)) (t : ℝ) (X : Op (Bits Λ)) :=
  ratio A K t * obs A X - t * gap A K X

lemma shifted_value (A K : Op (Bits Λ)) (t : ℝ) (X : Op (Bits Λ)) :
    shifted A K t X = value (A*tilt K t*X) / value A := by
  rw [shifted,ratio,gap,tilt,Matrix.mul_add,mul_one,Matrix.mul_smul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc A K X]
  simp only [obs,value,trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
  ring

lemma shifted_obs (h : 0 < value A) (u : 0 < ratio A K t) (X : Op (Bits Λ)) :
    shifted A K t X = ratio A K t * obs (A*tilt K t) X := by
  rw [shifted_value,obs,mass h]
  field_simp

lemma obs_change (h : 0 < value A) (u : 0 < ratio A K t) (X : Op (Bits Λ)) :
    obs (A*tilt K t) X - obs A X = -(t / ratio A K t) * gap A K X := by
  have e := shifted_obs h u X
  rw [shifted] at e
  field_simp
  linarith only [e]

lemma shift_pos (a : Network s A) (h : 0 < value A)
    (p : Point s i P) (q : Point s j Q) (v : Point s k K) (t : ℝ) :
    0 ≤ shifted A K t P * shifted A K t Q - ratio A K t * shifted A K t (P*Q) := by
  obtain ⟨p₁,rfl⟩ := p.dir
  obtain ⟨p₂,rfl⟩ := q.dir
  have w := rayleigh (a.mul (v.pulse a.signs t)) (Network.one a.signs) i j p₁ p₂
  simp only [mul_one] at w
  rw [Matrix.mul_assoc (A*tilt K t)] at w
  have e : ratio A K t = value (A*tilt K t) / value A := by
    rw [mass h];field_simp
  rw [sub_nonneg,shifted_value,shifted_value,shifted_value,e,div_mul_div_comm,
    div_mul_div_comm]
  exact div_le_div_of_nonneg_right w (mul_self_nonneg _)

end Magnets.Lee.Flow
