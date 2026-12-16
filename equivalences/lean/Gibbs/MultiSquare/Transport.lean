import Gibbs.MultiSquare.Filtered

/-! # Transfer a narrow level estimate between overlapping blocks -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}

lemma commute [Nonempty μ] (h : Cost g L) (q : ‖A‖ ≤ 1) :
    act g A * A = A * act g A := by
  apply sub_eq_zero.mp
  have k := h.first A A q
  rw [brack_apply A,sub_self,norm_zero,mul_zero] at k
  exact norm_le_zero_iff.mp k

lemma transport [Nonempty μ] (h : Cost g L) (q : ‖A‖ ≤ 1)
    (ρ : State μ) (B : Op μ) (a : ℝ) :
    amp ρ (center a B * act g A) ≤
      L*amp ρ (B-A) + amp ρ (center a A * act g A) + L*‖brack A B‖ := by
  have e : center a B * act g A = act g A * (B-A) + center a A * act g A -
      brack (act g A) B := by
    rw [center,center,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,commute h q,brack_apply]
    abel
  rw [e]
  apply (Detector.sub _ _ _).trans
  refine add_le_add ((Detector.add _ _ _).trans (add_le_add ?_ le_rfl))
    ((Detector.bound _ _).trans (h.first _ _ q))
  exact (amp_mul _ _ _).trans (mul_le_mul_of_nonneg_right (h.size _ q) (nn _ _))

lemma triple {x y z : ℝ} (q : 0 ≤ t) (v : t ≤ x+y+z) :
    t^2 ≤ 3*x^2 + 3*y^2 + 3*z^2 := by
  apply (pow_le_pow_left₀ q v _).trans
  linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

def edge (s l : ℕ) (L : ℝ) := L * (2*vol 2 (s+s)/vol 2 l)

lemma move (q : Probe H s η f) (h : Cost g L)
    (σ : State H.Space) (a : ℝ) (x y : Site 2) (l r : ℕ) :
    amp σ (center a (block r f y) * act g (block l f x))^2 ≤
      3*L^2*LocalAverage.cost σ f r l x y +
      3*amp σ (center a (block l f x) * act g (block l f x))^2 + 3*(edge s l L)^2 := by
  have t := (transport h (q.norm l x) σ (block r f y) a).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (q.cross l r x y) h.pos.le))
  apply (triple (nn _ _) t).trans_eq
  rw [mul_pow,←mul_assoc,LocalAverage.cost,edge]

end Gibbs.MultiSquare
