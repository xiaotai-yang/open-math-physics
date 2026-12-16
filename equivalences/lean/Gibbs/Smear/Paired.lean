import Gibbs.Smear.First

/-! # Two-sided annihilation yields a quadratic estimate -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


lemma paired (h : Tiny D x p a A) (z : Aᴴ * (v.state Λ).mat = 0)
    (ρ : State (D.V Λ)) (B : Op (D.V Λ)) :
    ‖ρ.mean (A*B)‖ ≤ factor p * a * avg v ρ p x * amp ρ B := by
  have k := Detector.cauchy ρ Aᴴ B
  rw [conjTranspose_conjTranspose] at k
  exact k.trans (mul_le_mul_of_nonneg_right (first_bound (Moment.star h) z ρ) (nn _ _))

theorem quadratic (h : Tiny D x (q+q) a A)
    (z : A * (v.state Λ).mat = 0) (t : Aᴴ * (v.state Λ).mat = 0)
    (ρ : State (D.V Λ)) :
    ‖ρ.mean A‖ ≤ factor q*factor (q+q)*a*avg v ρ q x ^ 2 := by
  obtain ⟨M,k,e⟩ := twice h z t
  rw [e,Parent.mean_sum,sq,←mul_assoc,show avg v ρ q x =
    ∑ y : Λ, w q x y.val * single v ρ y from rfl,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun y _ => ?_
  apply (paired (k y).1 (k y).2 ρ _).trans
  unfold avg single
  exact le_of_eq (by ring)

lemma hermitian (h : Tiny D x (q+q) a A) (z : A * (v.state Λ).mat = 0)
    (t : A.IsHermitian) (ρ : State (D.V Λ)) :
    ‖ρ.mean A‖ ≤ factor q*factor (q+q)*a*avg v ρ q x ^ 2 :=
  quadratic h z (by rw [t.eq,z]) ρ

end Gibbs.Smear
