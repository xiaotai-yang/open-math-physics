import Magnets.Ward.Trace

/-! # The leading term for two different spatial scales -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def mixed (X : Stream Λ) (a b c : Axis) (f h : Profile) :=
  Complex.I • (L X a c f (X b h) + L X c b f (X a h) + L X a b f (X c h))

def leading (X : Stream Λ) (h : Profile) (a b c : Axis) :=
  tension X h a b c - tension X h a c b - tension X h c b a

lemma tension_star (d : IsCurrent X) (p : star h = h) (a b c : Axis) :
    (tension X h a b c)ᴴ = tension X h a b c := by
  simp only [tension,value,conjTranspose_sub,turn_star,spin_star,d.real,p]

lemma complex_error (A B C P Q R : Op (Bits Λ)) (i : Pᴴ = P) (j : Qᴴ = Q) (k : Rᴴ = R)
    (p : ‖A - (-1:ℂ) • Complex.I • P‖ ≤ u) (q : ‖B - (-1:ℂ) • Complex.I • Q‖ ≤ u)
    (r : ‖C - (1:ℂ) • Complex.I • R‖ ≤ u) :
    ‖Complex.I • (Aᴴ+Bᴴ+Cᴴ) - (R-P-Q)‖ ≤ 3*u := by
  have f : Complex.I • (Aᴴ+Bᴴ+Cᴴ) - (R-P-Q) = Complex.I •
      ((A - (-1:ℂ) • Complex.I • P)ᴴ + (B - (-1:ℂ) • Complex.I • Q)ᴴ +
        (C - (1:ℂ) • Complex.I • R)ᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_smul,i,j,k,Complex.star_def,map_neg,map_one,
      Complex.conj_I]
    match_scalars <;> (try ring_nf) <;> simp [Complex.I_sq]
  rw [f,norm_smul,Complex.norm_I,one_mul]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose,l2_opNorm_conjTranspose]
  linarith only [p,q,r]

variable (W : Band h n t K)

lemma Band.mixed_sum (E : Expansion X r K) (p : ProfileAt h n K) (l : r ≤ t)
    (e : Frame a b c 1) :
    ‖(∑ i ∈ W.all, (W.weight:ℂ) • mixed X a b c (star (W.field i)) h) -
      leading X h a b c‖ ≤ 3*(bandFactor K*loss n t 1) := by
  have y (a b c) : (W.applyTo X a b (X c h))ᴴ =
      ∑ i ∈ W.all, (W.weight:ℂ) • L X a b (star (W.field i)) (X c h) := by
    simp only [applyTo,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,E.current.L_star,E.current.real,p.real]
  have z := complex_error _ _ _ _ _ _
    (tension_star E.current p.real a c b) (tension_star E.current p.real c b a)
    (tension_star E.current p.real a b c) (W.response E p l e.flip.cycle)
    (W.response E p l e.cycle.flip) (W.response E p l e)
  rw [y,y,y] at z
  simp only [leading,mixed,smul_add,sum_add_distrib]
  simp only [smul_add,Finset.smul_sum] at z
  simp only [smul_comm (W.weight:ℂ) Complex.I]
  exact z

end Magnets.Ward
