import Magnets.Barrier.Kinetic
import Gibbs.SpatialGradient.First

/-! # An exponential profile measured from the actual support -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {x y : Site d}

open CkgGap Gibbs.Deflection
namespace Barrier
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {D : Energy μ} {A B P : Op μ}
  {b c v w ε T a C : ℝ} {F : Family d} {Q : Region d} {U : Op S.Space}

open Gibbs.SpatialGradient

theorem far (w : Bounds F R J) :
    ∃ C a, 0 < C ∧ 0 < a ∧ ∀ S ∈ F, ∀ {Q : Region d} (h : Q.Nonempty), Q ⊆ S.sites →
    ∀ U : Op S.Space, Supported Q U → ‖U‖ ≤ 1 →
    ∀ (i : S.sites) (j : Axis),
      Gradient S.energy (onsite S.sites (i,j)) U (S.target.eval sqrt) (C * Gibbs.decay a h i.val) := by
  obtain ⟨C,p,k⟩ := truncation w
  let v := 4*hamCost d R J
  let a := CKG.Modes.reduced v
  have n : 0 ≤ v := mul_nonneg (by norm_num) (hamCost_nonneg _ _ w.nonneg)
  have b := CKG.Modes.reduced_pos n
  refine ⟨2*(C*exp (1/2)+1)+2,a,by positivity,b,?_⟩
  intro S m Q h l U u e i j t
  apply (size_le S.energy (brack U (spin S i j t))).trans
  have f := (simple e _).trans (mul_le_of_le_one_right zero_le_two (spin_bound (H:=S) i j t))
  unfold Gibbs.decay
  apply cut_time n (show 0 < C*exp (1/2)+1 by positivity) _ f
  -- For a site of Q use the trivial commutator bound separately.
  cases g : Gibbs.radius h i.val with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one]
    apply f.trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg n (abs_nonneg t))))
    exact le_mul_of_one_le_right zero_le_two (le_add_of_nonneg_left (by positivity))
  | succ r =>
    obtain ⟨B,z,o⟩ := k S m i j t r
    have y := commute hood_sub l z u (disjoint_left.mpr (by
      intro x hx xq
      have := Gibbs.radius_le h xq (Response.near_patch.mp hx).2.symm
      omega))
    have x : brack U B = 0 := sub_eq_zero.mpr y.symm.eq
    have j₁ := simple e (spin S i j t-B)
    rw [map_sub,x,sub_zero] at j₁
    apply (j₁.trans (mul_le_mul_of_nonneg_left o zero_le_two)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le_two)
      (exp_nonneg _)) (exp_nonneg _))
    rw [←mul_assoc 2 C (exp (1/2)), mul_assoc (2*C) (exp (1/2)),←exp_add]
    push_cast
    unfold v
    ring_nf
    exact le_rfl

end Barrier
end Magnets
