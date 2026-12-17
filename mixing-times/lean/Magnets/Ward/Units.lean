import Magnets.Ward.Fine

/-! # Bounds in units of a packet radius -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def invs (s : ℕ) := (s:ℝ)⁻¹

lemma invs_pos (p : 0 < s) : 0 < invs s := by unfold invs; positivity
lemma invs_le (p : 0 < s) : invs s ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr p)

lemma invs_cancel (p : 0 < s) : invs s * s = 1 :=
  inv_mul_cancel₀ (by positivity)

lemma ball_cost (x : Site 2) (p : 0 < s) : ((ball x s).card:ℝ) * invs s ^ 2 ≤ 9 := by
  rw [ball_card,invs,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  push_cast
  have h : (1:ℝ) ≤ s := Nat.one_le_cast.mpr p
  nlinarith

structure Packet (x : Site 2) (s : ℕ) (γ : ℝ) (f : Profile) : Prop where
  positive : 0 < s
  height : 0 < γ
  small : Within (ball x s) f
  size : ∀ y, ‖f y‖ ≤ γ
  slope : Lipschitz (γ*invs s) f

lemma Packet.starred (p : Packet x s γ f) : Packet x s γ (star f) :=
  ⟨p.positive,p.height,p.small.starred,fun y => by
    rw [Pi.star_apply,norm_star]; exact p.size y,p.slope.starred⟩

lemma Packet.level (p : Packet x s γ f) (U : Region 2) : Level U f γ (invs s) :=
  ⟨p.height.le,(invs_pos p.positive).le,p.slope,fun y _ => p.size y⟩

lemma Packet.pos (p : Packet x s γ f) : 0 < γ*invs s :=
  mul_pos p.height (invs_pos p.positive)

lemma Packet.shift (p : Packet y t γ f) (x : Site 2) (rs : r ≤ s) (v : 0 < s) :
    Level (ball x (s+r)) (offset f x) (2*γ*s*invs t) (invs s) := by
  have a := p.height
  have b := invs_pos p.positive
  refine ⟨by positivity,(invs_pos v).le,?_,?_⟩
  · intro i j n h
    apply (p.slope.shift x _ _ _ h).trans
    have e : 2*γ*s*invs t*invs s = 2*(γ*invs t) := by
      linear_combination (2*γ*invs t) * invs_cancel v
    rw [e]
    nlinarith only [mul_nonneg p.pos.le (Nat.cast_nonneg (α:=ℝ) n)]
  intro i h
  rw [offset_eval]
  apply (p.slope _ _ _ (mem_ball.mp h)).trans
  push_cast
  have w : (r:ℝ) ≤ s := Nat.cast_le.mpr ‹r ≤ s›
  nlinarith only [mul_le_mul_of_nonneg_left w p.pos.le]

def rate (K α γ : ℝ) := 20*K^2*α*γ

lemma rate_pair (i : 1 ≤ K) (h : 0 ≤ α) (j : 0 ≤ γ) (q : 0 < s)
    (p : v ≤ 2) (x : Site 2) :
    K*(ball x s).card*(v*invs s*α*(γ*invs s)) ≤ rate K α γ := by
  have f := zero_le_one.trans i
  have y := mul_le_mul_of_nonneg_left (ball_cost x q) (show 0 ≤ 2*K*α*γ by positivity)
  have e := mul_le_mul_of_nonneg_left p
    (show 0 ≤ K*(ball x s).card*(invs s)^2*α*γ by positivity)
  have w := mul_le_mul_of_nonneg_right (show 18*K ≤ 20*K^2 by nlinarith) (mul_nonneg h j)
  unfold rate
  linarith only [y,e,w]

lemma rate_cube (i : 1 ≤ K) (_j : 0 ≤ α) (_h : 0 ≤ γ) (q : 0 < s) (x : Site 2) :
    3*K^3*(ball x s).card*(invs s)^2*α^2*γ^2 ≤ (rate K α γ)^2 := by
  have y := mul_le_mul_of_nonneg_left (ball_cost x q)
    (show 0 ≤ 3*K^3*α^2*γ^2 by positivity)
  have z := mul_le_mul_of_nonneg_right (show 27*K^3 ≤ 400*K^4 by
    linarith only [pow_le_pow_right₀ i (by decide : 3 ≤ 4),show 0 ≤ K^4 by positivity])
    (show 0 ≤ α^2*γ^2 by positivity)
  unfold rate
  linarith only [y,z]

end Magnets.Ward
