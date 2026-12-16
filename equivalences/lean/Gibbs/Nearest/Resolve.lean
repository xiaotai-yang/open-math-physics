import Gibbs.Nearest.Moment

/-! # Factor a general local annihilator through the one-site misses -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Nearest
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}


lemma coefficient (h : Tiny D x (p+q) a A) (z : A * (v.state Λ).mat = 0)
    (l : Earlier x y Λ I) :
    Tiny D x p (factor (p+q)*a*w q x y) (A * pass v Λ I) := by
  have k := small_inside h z l (n:=1) (by omega)
  rw [Nat.cast_one,one_pow,mul_one] at k
  refine ⟨k,fun n _ => ?_⟩
  rcases le_or_gt n (Weight.sep x y+3) with g|g
  · exact ⟨0,Local.zero _ _,by rw [zero_sub,norm_neg];exact small_inside h z l g⟩
  exact small_outside h l v g

/-- The projection on earlier sites both localizes the coefficient and
makes it small at large distance. No infinite decomposition is required. -/
theorem resolve (h : Tiny D x (p+q) a A) (z : A * (v.state Λ).mat = 0) :
    ∃ B : Λ → Op (D.V Λ),
      (∀ y, Tiny D x p (factor (p+q)*a*w q x y.val) (B y)) ∧
      A = ∑ y : Λ, B y * miss v Λ {y.val} := by
  obtain ⟨P,l,e⟩ := first v Λ x Λ
  refine ⟨fun y => A * pass v Λ (P y.val),fun y => coefficient h z (l y.val y.property),?_⟩
  have k := congrArg (fun X => A*X) e
  dsimp only at k
  rw [miss,pass_whole,Matrix.mul_sub,mul_one,z,sub_zero] at k
  simp only [Finset.mul_sum,←Matrix.mul_assoc] at k
  have b := sum_attach Λ (fun y => A * pass v Λ (P y) * miss v Λ {y})
  rw [attach_eq_univ] at b
  exact k.symm.trans b.symm

end Gibbs.Nearest
