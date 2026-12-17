import Magnets.Ward.Radial

/-! # Normalization of translated packets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


def mass (t : ℕ) := ∑ a ∈ ball 0 t, (tent t a 0)^2
def gram (t : ℕ) (x y : Site 2) :=
  (∑ a ∈ ball x t, tent t a x * tent t a y)/mass t

lemma tent_half (p : 0 < t) (m : a ∈ ball x (t/2)) : 1/2 ≤ tent t a x := by
  have j := nearby.mpr (mem_ball.mp m)
  have y : (t:ℝ) ≤ 2*(((t-rad x a:ℕ)):ℝ) := by
    exact_mod_cast (show t ≤ 2*(t-rad x a) by omega)
  rw [tent,rad_symm]
  linarith only [invs_cancel p,mul_le_mul_of_nonneg_right y (invs_pos p).le]

lemma mass_lower (p : 0 < t) : (t:ℝ)^2 ≤ 4*mass t := by
  let S := ball (0:Site 2) (t/2)
  have y : ∑ _a ∈ S, (1:ℝ)/4 ≤ mass t := by
    refine (sum_le_sum (g:=fun a => tent t a 0 ^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun i m => mem_ball.mpr
        ((mem_ball.mp m).mono (by omega))) (fun _ _ _ => sq_nonneg _))
    intro i m
    nlinarith only [tent_half p m]
  rw [sum_const,nsmul_eq_mul] at y
  have m : t^2 ≤ S.card := by
    unfold S
    rw [ball_card]
    exact Nat.pow_le_pow_left (by omega) _
  linarith only [show (t:ℝ)^2 ≤ S.card by exact_mod_cast m,y]

lemma mass_pos (p : 0 < t) : 0 < mass t := by
  linarith only [mass_lower p,show 0 < (t:ℝ)^2 by positivity]

lemma mass_eq (t : ℕ) (x : Site 2) (v : ball x t ⊆ S) :
    ∑ a ∈ S, (tent t a x)^2 = mass t := by
  symm
  refine Eq.trans ?_ (sum_subset v (fun a _ m => by rw [tent_zero m];simp))
  symm
  refine sum_bij' (fun a _ => a-x) (fun a _ => a+x) ?_ ?_
    (fun a _ => sub_add_cancel _ _) (fun a _ => add_sub_cancel_right _ _) ?_
  · intro a m
    rw [mem_ball,←nearby,rad_zero,nearby]
    exact mem_ball.mp m
  · intro a m
    rw [mem_ball,←nearby,←rad_zero,add_sub_cancel_right,nearby]
    exact mem_ball.mp m
  intro a _
  dsimp only [tent]
  rw [rad_symm,rad_symm (a-x),rad_zero]

lemma gram_eq (t : ℕ) (x y : Site 2) (v : ball x t ⊆ S) :
    gram t x y = (∑ a ∈ S, tent t a x * tent t a y)/mass t := by
  rw [gram,sum_subset v (fun a _ m => by rw [tent_zero m,zero_mul])]

lemma gram_unit (p : 0 < t) (x y : Site 2) : gram t x y ∈ Set.Icc (0:ℝ) 1 := by
  let I := ball x t ∪ ball y t
  have i : ball x t ⊆ I := subset_union_left
  have j : ball y t ⊆ I := subset_union_right
  have u := mass_pos p
  rw [gram_eq _ _ _ i]
  refine ⟨div_nonneg (sum_nonneg fun a _ =>
    mul_nonneg (tent_unit p a x).1 (tent_unit p a y).1) u.le,(div_le_iff₀ u).mpr ?_⟩
  have e := sum_nonneg (s:=I) (fun a _ => sq_nonneg (tent t a x-tent t a y))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    mass_eq _ _ i,mass_eq _ _ j] at e
  linarith only [e]

end Magnets.Ward
