import Gibbs.Smear.Average

/-! # A local annihilator costs at most the local average -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]


theorem first_bound (h : Tiny D x q a A) (z : A * (v.state Λ).mat = 0)
    (ρ : State (D.V Λ)) : amp ρ A ≤ factor q*a*avg v ρ q x := by
  obtain ⟨M,k,e⟩ := resolve (p:=0) (q:=q) (by simpa using h) z
  rw [e,avg,mul_sum]
  refine (sum_amp _ _ _).trans (sum_le_sum fun y _ => ?_)
  rw [←mul_assoc]
  exact (amp_mul ρ _ _).trans (mul_le_mul_of_nonneg_right
    (by simpa only [zero_add] using (k y).1) (nn _ _))

lemma twice (h : Tiny D x (p+q) a A)
    (z : A * (v.state Λ).mat = 0) (t : Aᴴ * (v.state Λ).mat = 0) :
    ∃ M : Λ → Op (D.V Λ),
      (∀ y, Tiny D x p (factor (p+q)*a*w q x y.val) (M y) ∧
        (M y)ᴴ * (v.state Λ).mat = 0) ∧ A = ∑ y : Λ, M y * miss v Λ {y.val} := by
  obtain ⟨P,l,e⟩ := Nearest.first v Λ x Λ
  refine ⟨fun y => A * pass v Λ (P y.val),fun y => ⟨coefficient h z
    (l y.val y.property),?_⟩,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,t,Matrix.mul_zero]
  have k := congrArg (fun X => A*X) e
  dsimp only at k
  rw [miss,pass_whole,Matrix.mul_sub,mul_one,z,sub_zero] at k
  simp only [Finset.mul_sum,←Matrix.mul_assoc] at k
  have b := sum_attach Λ (fun y => A * pass v Λ (P y) * miss v Λ {y})
  rw [attach_eq_univ] at b
  exact k.symm.trans b.symm

end Gibbs.Smear
