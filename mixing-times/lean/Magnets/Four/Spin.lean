import Magnets.Lee.Thermal

/-! # Three real components of a spin in a signed frame -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def north : Direction := ⟨0,1,by norm_num⟩
def south : Direction := ⟨1,0,by norm_num⟩

def basis (s : ι → ℝ) (x : Λ) (a : Axis) := (s x.val:ℂ) • onsite Λ (x,a)
def plus (s : ι → ℝ) (x : Λ) := insert s x north
def minus (s : ι → ℝ) (x : Λ) := insert s x south
def pole (s : ι → ℝ) (x : Λ) := basis s x 2

lemma insert_mark (s : ι → ℝ) (x : Λ) (p : Direction) :
    insert s x p = (s x.val:ℂ) • atSite x (p.mark 1) := by
  simp only [insert,Direction.mark,Complex.ofReal_one,one_smul,map_smul]

lemma north_mark : north.mark 1 = (1/2:ℂ) • (pauli 0 + Complex.I • pauli 1) := by
  ext i j : 1
  cases i <;> cases j <;>
    norm_num [Direction.mark,Direction.vec,Direction.perp,rot,north,vecMulVec_apply,pauli,
      Complex.I_mul_I]

lemma south_mark : south.mark 1 = (1/2:ℂ) • (Complex.I • pauli 1 - pauli 0) := by
  ext i j : 1
  cases i <;> cases j <;>
    norm_num [Direction.mark,Direction.vec,Direction.perp,rot,south,vecMulVec_apply,pauli,
      Complex.I_mul_I]

lemma plus_eq (s : ι → ℝ) (x : Λ) :
    plus s x = (1/2:ℂ) • (basis s x 0 + Complex.I • basis s x 1) := by
  simp only [plus,insert_mark,north_mark,map_smul,map_add,basis,onsite]
  module

lemma minus_eq (s : ι → ℝ) (x : Λ) :
    minus s x = (1/2:ℂ) • (Complex.I • basis s x 1 - basis s x 0) := by
  simp only [minus,insert_mark,south_mark,map_smul,map_sub,basis,onsite]
  module

lemma signed_dot (s : ι → ℝ) (x y : Λ) :
    ((s x.val*s y.val:ℝ):ℂ) • dot x y =
    pole s x*pole s y - (2:ℂ) • (plus s x * minus s y + minus s x * plus s y) := by
  simp only [dot,Fin.sum_univ_three,plus_eq,minus_eq,pole,basis,Complex.ofReal_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

lemma basis_norm (h : Signs s) (x : Λ) (a : Axis) : ‖basis s x a‖ = 1 := by
  rw [basis,norm_smul,onsite_norm]
  rcases (h x.val).cases with e | e <;> simp [e]

end Magnets.Lee
