import Magnets.Ward.Window

/-! # Two derivatives on a single current -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma Expansion.double_ad (E : Expansion X r K) (i : 1 ≤ K)
    (a b c : Axis) (q : Packet x s γ g) (h : Lipschitz u f) (j : 0 < u) :
    ‖X b (star g) ◃ₘ X a g ◃ₘ X c f‖ ≤ 9*K^3*γ^2*u := by
  have v := zero_lt_one.trans_le i
  have w := q.pos
  have p := E.power b v.le q.starred.slope w.le
  have e := E.power c v.le h j.le
  have d := E.pieces a q.small q.slope w.le (by decide : 2 ≤ 7)
  have t := (p.pieces (mul_pos v w) (by decide : 0 ≤ 2)
    (e.pieces (mul_pos v j) (by decide) d)).norm
  rw [turn_opp (X a g),show -(X c f ◃ₘ X a g) = (-1:ℂ) • (X c f ◃ₘ X a g)
    by simp,turn_smulR,norm_smul,norm_neg,norm_one,one_mul]
  have v' := mul_le_mul_of_nonneg_left (ball_cost x q.positive)
    (show 0 ≤ K^3*γ^2*u by positivity)
  exact t.trans (by linarith only [v'])

lemma Expansion.double_turn (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c z)
    (q : Packet x s γ g) (h : Lipschitz u f) (j : 0 < u) :
    ‖spin Λ b (star g) ◃ₘ spin Λ a g ◃ₘ X c f‖ ≤ 18*K*s*γ^2*u := by
  have y := invs_pos q.positive
  have p := q.height
  have w := zero_lt_one.trans_le i
  rw [E.formula,turn_sumR,turn_sumR]
  refine (E.collect (ball x s) (show 0 ≤ 2*invs s*γ*γ*u by positivity)
    (fun e => spin Λ b (star g) ◃ₘ spin Λ a g ◃ₘ e.part c f) ?_ ?_).trans ?_
  · intro t _ m
    have n := separate (spin_small (Λ:=Λ) (a:=a) q.small)
      (((E.term t).support c).cmul ((E.term t).df f)) m.symm
    simp only [Term.part,turn_comm n,turn_zeroR]
  · intro t _ _
    exact (E.term t).two_bound c (by
      rw [(E.term t).vector.other e.flip.cycle,turn_smulR,
        (E.term t).vector.same,smul_zero]) (q.starred.level _) (q.level _) h j.le
  have v := mul_le_mul_of_nonneg_left (ball_cost x q.positive)
    (show 0 ≤ 2*K*s*γ^2*u by positivity)
  linear_combination v - (2*K*(ball x s).card*invs s*γ^2*u) * invs_cancel q.positive

def localFactor (K γ : ℝ) := 27*K^3*γ^2

theorem Expansion.window (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c z)
    (q : Packet x s γ g) (h : CloseOn (ball x (3*s)) u f) (j : 0 < u) (l : r ≤ s) :
    ‖L X a b g (X c f)‖ ≤ localFactor K γ * s * u := by
  rw [E.slice q a b c l f,L_eq]
  have w := zero_lt_one.trans_le i
  have y : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr q.positive
  refine (norm_sub_le _ _).trans ((add_le_add (E.double_turn i e q h.extend j)
    (E.double_ad i a b c q h.extend j)).trans ?_)
  have z₀ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ i (by decide : 1 ≤ 3))
    (show 0 ≤ (s:ℝ)*γ^2*u by positivity)
  unfold localFactor
  linarith only [z₀,mul_le_mul_of_nonneg_right y (show 0 ≤ K^3*γ^2*u by positivity)]

end Magnets.Ward
