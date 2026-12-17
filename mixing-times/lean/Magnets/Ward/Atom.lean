import Magnets.Ward.Transport

/-! # Errors on one vector term -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

variable (W : Band h n t K)

lemma Term.in_ball (e : Term Λ) : e.sites ⊆ ball e.left e.sites.card :=
  fun _ i => mem_ball.mpr (e.near _ e.fits.1 _ i)

lemma Term.small_offset (e : Term Λ) (p : Lipschitz u f) (i : 0 ≤ u)
    (y : Site 2) (m : y ∈ e.sites) : ‖offset f e.left y‖ ≤ u * cost e.sites := by
  rw [offset_eval]
  exact (p _ _ _ (e.near _ e.fits.1 _ m)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) i)

lemma Term.quadratic (e : Term Λ) (p : Lipschitz u f) (i : 0 ≤ u) (a b c : Axis) :
    ‖rotateTwice a b (offset f e.left) (e.val c)‖ ≤ cost e.sites^4 * e.size * u^2 := by
  have j := cost_nonneg e.sites
  have m := local_cost (e.support c) a (show 0 ≤ u*cost e.sites by positivity)
    (e.small_offset p i)
  rw [rotateTwice,offset_star]
  refine (local_cost ((e.support c).rotate _ _) b (by positivity)
    (e.small_offset p.starred i)).trans ?_
  exact (mul_le_mul_of_nonneg_left (m.trans
    (mul_le_mul_of_nonneg_left (e.norm _) (by positivity))) (by positivity)).trans_eq
      (by ring)

lemma Term.linear (e : Term Λ) (a : Axis)
    (p : CloseOn (ball e.left e.sites.card) u f) (i : 0 ≤ u) :
    ‖spin Λ a f ◃ₘ e.val a‖ ≤ cost e.sites^2 * e.size * u := by
  have j := cost_nonneg e.sites
  have m := local_cost (e.support a) a (show 0 ≤ u*cost e.sites by positivity)
    (e.small_offset p.extend i)
  have t : spin Λ a (offset (f ∘ clip e.left e.sites.card) e.left) ◃ₘ e.val a =
      spin Λ a f ◃ₘ e.val a := by
    rw [offset,map_sub,map_smul,turn_subL,turn_smulL,e.vector.same,smul_zero,sub_zero]
    exact turn_eq (e.support a) _ (fun y k => by simp only [Function.comp_apply,clip_id (e.in_ball k)])
  rw [←t]
  exact m.trans ((mul_le_mul_of_nonneg_left (e.norm _) (by positivity)).trans_eq (by ring))

lemma Term.control (e : Term Λ) (a b c : Axis)
    (p : CloseOn (ball e.left e.sites.card) u f) (i : 0 ≤ u) :
    ‖transport e.val a b c f‖ ≤ 3*cost e.sites^2 * e.size * u := by
  rw [transport]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (e.linear a p i) (e.linear b p.starred i))) (e.linear c p i)).trans_eq
      (by ring))

lemma Term.away (e : Term Λ) (p : Small e.sites t) (q : Within (ball x t) f)
    (k : x ∉ ball e.left (4*t)) (a b c : Axis) :
    rotateTwice a b (offset f e.left) (e.val c) = 0 := by
  have m : ∀ y ∈ e.sites, f y = 0 :=
    fun _ i => q _ (fun v => k (mem_ball.mpr (((p _ e.fits.1 _ i).trans
      (mem_ball.mp v).symm).mono (by omega))))
  have s : ∀ y ∈ e.sites, offset f e.left y = (0:Profile) y :=
    fun _ i => by rw [offset_eval,m _ i,m _ e.fits.1,sub_self]; rfl
  rw [rotateTwice,turn_eq (e.support c) a s,map_zero,turn_zeroL,turn_zeroR]

end Magnets.Ward
