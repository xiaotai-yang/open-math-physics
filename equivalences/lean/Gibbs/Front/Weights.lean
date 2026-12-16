import Gibbs.Averaging.Iteration
import Gibbs.Averaging.Replacement

/-! # Exponential weights for the center and the radius of a term -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}

abbrev Index (d : ℕ) := Site d × ℕ

def items (Λ : Region d) (N : ℕ) := Λ ×ˢ range (N+1)

def weight (a : ℝ) (h : I.Nonempty) (p : Index d) :=
  exp (-(3*a)*p.2) * decay a h p.1

def touches (p q : Index d) := Near (p.2+q.2) p.1 q.1

lemma pos (a : ℝ) (h : I.Nonempty) (p : Index d) : 0 < weight a h p :=
  mul_pos (exp_pos _) (decay_pos _ _ _)

def cost (a : ℝ) (x : Site d) (q : Index d) :=
  exp (-a*(q.2:ℝ))*decay a (singleton_nonempty x) q.1

lemma expense (a : ℝ) (x : Site d) (q : Index d) : 0 ≤ cost a x q :=
  mul_nonneg (exp_pos _).le (decay_pos _ _ _).le

lemma spread {p q : Index d} (j : 0 < a) (h : I.Nonempty) (e : touches p q) :
    exp (-(5*a)*p.2) * weight a h q ≤ weight a h p * cost a p.1 q := by
  have r := radius_triangle h (show Near (p.2+q.2) p.1 q.1 from e).symm
  have t := radius_le (singleton_nonempty p.1) (mem_singleton_self _)
    (show Near (p.2+q.2) p.1 q.1 from e)
  have o : (radius h p.1:ℝ) ≤ radius h q.1 + ((p.2:ℝ)+q.2) := by exact_mod_cast r
  have l : (radius (singleton_nonempty p.1) q.1:ℝ) ≤ (p.2:ℝ)+q.2 := by exact_mod_cast t
  unfold weight cost decay
  simp only [←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left o j.le,mul_le_mul_of_nonneg_left l j.le]

end Gibbs.Front
