import Magnets.Lee.Pulse

/-!
# Rayleigh inequality along a circular product

Turn the first pulse imaginary. The slope at the second pulse is
precisely the Rayleigh difference. This argument only uses continuity
of the inequality, so there is no division by the partition function.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def value {κ : Type} [Fintype κ] (M : Op κ) : ℝ := (trace M).re

lemma slope_real {a b c d : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hc : c.im = 0)
    (hd : d.im = 0) (e : 0 ≤ ((a+Complex.I*b)*conj (c+Complex.I*d)).im) :
    a.re*d.re ≤ b.re*c.re := by
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,ha,hb,hc,hd] at e
  linarith only [e]

theorem rayleigh (a : Network s A) (b : Network s B) (x y : Λ) (p q : Direction) :
    value (A*B) * value (A*insert s x p*B*insert s y q) ≤
      value (A*insert s x p*B) * value (A*B*insert s y q) := by
  have h := ((a.closed.mul (stable_pulse s x p
    (z:=Complex.I) (by simp)).closed a.signs).mul b.closed a.signs).slope a.signs y q
  simp only [Matrix.mul_add,mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
    trace_add,trace_smul,smul_eq_mul] at h
  have m := a.real.mul b.real
  have n := (a.real.mul (plain_insert s x p)).mul b.real
  have r := plain_insert s y q
  exact slope_real m.imag n.imag (m.mul r).imag (n.mul r).imag h

end Magnets.Lee
