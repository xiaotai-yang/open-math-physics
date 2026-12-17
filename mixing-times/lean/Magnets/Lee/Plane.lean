import Magnets.Lee.Tensor

/-!
# The two oriented half-planes in homogeneous coordinates

Only the sign of a real area matters. This removes divisions at the
vertical axis and makes degeneracy of a boundary vector harmless.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

abbrev V := Bool → ℂ

def pair (a b : ℂ) : V := fun i => if i then b else a

@[simp] lemma first (a b : ℂ) : pair a b false = a := rfl
@[simp] lemma last (a b : ℂ) : pair a b true = b := rfl

def area (x : V) := (conj (x false) * x true).im
def pos (s : ℝ) (x : V) := 0 < s * area x

def rot (x : V) := pair (x true) (-x false)

lemma inner (x y : V) : x ⬝ᵥ y = x false*y false + x true*y true := by
  rw [dotProduct,Fintype.sum_bool,add_comm]

lemma area_eq (x : V) :
    area x = (x false).re * (x true).im - (x false).im * (x true).re := by
  simp [area,Complex.mul_im,sub_eq_add_neg]

lemma area_scale (z : ℂ) (x : V) : area (z • x) = ‖z‖^2 * area x := by
  simp only [area_eq,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.sq_norm,Complex.normSq_apply]
  ring

lemma area_rot (x : V) : area (rot x) = area x := by
  simp only [area_eq,rot,first,last,Complex.neg_im,Complex.neg_re];ring

lemma pos.rotate (p : pos s x) : pos s (rot x) := by rwa [pos,area_rot]

lemma pos.first_ne (p : pos s x) : x false ≠ 0 := by
  intro w
  simp [pos,area,w] at p

lemma perpendicular (p : pos s x) (h : x ⬝ᵥ y = 0) : 0 ≤ s * area y := by
  have q : y = (-(y true)/x false) • rot x := by
    have u := p.first_ne
    rw [inner] at h
    funext i
    cases i <;> simp only [Pi.smul_apply,smul_eq_mul,rot,first,last] <;>
      field_simp
    linear_combination h
  rw [q,area_scale,area_rot,mul_left_comm]
  exact mul_nonneg (sq_nonneg _) (le_of_lt p)

lemma opposite (p : pos s x) (q : pos (-s) y) : x ⬝ᵥ y ≠ 0 := by
  intro h
  unfold pos at q
  linarith only [q,perpendicular p h]

def Pure (s : ℝ) (A : Op Bool) :=
  ∃ x y : V, pos (-s) x ∧ pos s y ∧ A = vecMulVec x y

lemma Pure.ne (p : Pure s A) : trace A ≠ 0 := by
  obtain ⟨x,y,u,v,rfl⟩ := p
  rw [trace_vecMulVec,dotProduct_comm]
  exact opposite v u

end Magnets.Lee
