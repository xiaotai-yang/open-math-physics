import Magnets.Flow.Quadratic

/-! # Normalized insertions and real tilts of a transfer matrix -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {ι : Type} [DecidableEq ι] {Λ S T U : Finset ι}
  {i j k x y : Λ} {A B G H P Q K M : Op (Bits Λ)} {s : ι → ℝ}
  {p q : Direction} {ρ : State (Bits Λ)}

def obs (A P : Op (Bits Λ)) := value (A*P) / value A
def gap (A P Q : Op (Bits Λ)) := obs A P * obs A Q - obs A (P*Q)
def tilt (K : Op (Bits Λ)) (t : ℝ) := (1:Op (Bits Λ)) + (t:ℂ) • K
def ratio (A K : Op (Bits Λ)) (t : ℝ) := 1+t*obs A K

/-- A real pulse in an oriented rank-one nilpotent direction. -/
structure Point (s : ι → ℝ) (i : Λ) (P : Op (Bits Λ)) : Prop where
  dir : ∃ p : Direction, P = insert s i p
  bound : ‖P‖ ≤ 4

lemma Point.nil (a : Point s i P) : P*P = 0 := by
  obtain ⟨p,rfl⟩ := a.dir
  rw [insert,← map_mul,Direction.nil,map_zero]

lemma Point.pulse (a : Point s i P) (g : Signs s) (t : ℝ) : Network s (tilt P t) := by
  obtain ⟨p,rfl⟩ := a.dir
  exact Lee.pulse g i p t

lemma Point.support (a : Point s i P) : Supported {i.val} P := by
  obtain ⟨p,rfl⟩ := a.dir
  unfold insert atSite
  exact Supported.of_local _ _

lemma diagonal (p : Point s i P) (A : Op (Bits Λ)) :
    √(gap A P P) = |obs A P| := by
  rw [gap,p.nil,← sq]
  have e : obs A 0 = 0 := by simp [obs,value]
  rw [e,sub_zero,sqrt_sq_eq_abs]

lemma gap_pos (a : Network s A) (p : Point s i P) (q : Point s j Q) :
    0 ≤ gap A P Q := by
  obtain ⟨P₀,rfl⟩ := p.dir
  obtain ⟨Q₀,rfl⟩ := q.dir
  have e := rayleigh a (Network.one a.signs) i j P₀ Q₀
  simp only [mul_one,Matrix.mul_assoc] at e
  by_cases z : value A = 0
  · simp [gap,obs,z]
  rw [gap,sub_nonneg,obs,obs,obs,div_mul_div_comm]
  rw [← mul_div_mul_left _ _ z]
  exact div_le_div_of_nonneg_right e (mul_self_nonneg _)

lemma mass (p : 0 < value A) (K : Op (Bits Λ)) (t : ℝ) :
    value (A*tilt K t) = value A * ratio A K t := by
  rw [ratio,obs,tilt,Matrix.mul_add,mul_one,Matrix.mul_smul,value,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
  unfold value at p ⊢
  field_simp

end Magnets.Lee.Flow
