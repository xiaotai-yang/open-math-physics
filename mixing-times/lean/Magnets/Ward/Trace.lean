import Magnets.Ward.Drift

/-! # The leading second derivative of one band -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def tension (X : Stream Λ) (h : Profile) (a b c : Axis) :=
  value (fun j => X j h) a b c h

structure ProfileAt (h : Profile) (n : ℕ) (K : ℝ) : Prop where
  large : 1 ≤ K
  real : star h = h
  slope : Lipschitz (invs n) h
  small : ∃ S : Region 2, Within S h ∧ (S.card:ℝ)*(invs n)^2 ≤ K

def bandFactor (K : ℝ) := 4*K^5 + 9*K^6

lemma factor_pos (q : 1 ≤ K) : 0 < bandFactor K := by unfold bandFactor; positivity

variable (W : Band h n t K)

lemma Band.split (E : Expansion X r K) (a b c : Axis) (z : ℂ) :
    W.applyTo X a b (X c h) - z • (Complex.I • tension X h a b c) =
      (∑ i ∈ E.all, W.drift (E.term i) a b c z) -
      ∑ j ∈ W.all, (W.weight:ℂ) • (X b (star (W.field j)) ◃ₘ X a (W.field j) ◃ₘ X c h) := by
  simp only [applyTo,L_eq,drift,tension,value,rotateTwice,
    smul_sub,sum_sub_distrib]
  have x (a : Axis) : spin Λ a h ◃ₘ X a h =
      ∑ i ∈ E.all, spin Λ a h ◃ₘ (E.term i).part a h := by rw [E.formula,turn_sumR]
  rw [x,x,x]
  simp only [Finset.smul_sum]
  conv_lhs =>
    enter [1,1,2,j,2]
    rw [E.formula c h,turn_sumR,turn_sumR]
  simp only [Finset.smul_sum]
  rw [sum_comm (s:=W.all) (t:=E.all)]
  module

lemma Band.drift_sum (E : Expansion X r K) (p : ProfileAt h n K) (l : r ≤ t)
    (v : Frame a b c z) :
    ‖∑ i ∈ E.all, W.drift (E.term i) a b c z‖ ≤ 4*K^5 * loss n t 1 := by
  obtain ⟨S,y,q⟩ := p.small
  have u := invs_pos W.large
  have g := loss_pos W.large W.positive 1
  have j := p.large
  refine (E.collect S (show 0 ≤ 4*K^3*(invs n)^2*loss n t 1 by positivity)
    (fun e => W.drift e a b c z) ?_ ?_).trans ?_
  · intro i _ d
    simp only [drift,Term.silent _ _ y d,rotateTwice,value,turn_zeroR,smul_zero,
      sum_const_zero,sub_zero]
  · intro i m _
    exact W.drift_bound p.large p.slope p.real v _ (fun _ h _ k =>
      (E.small i m _ h _ k).mono l)
  linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 4*K^4*loss n t 1 by positivity)]

theorem Band.response (E : Expansion X r K) (p : ProfileAt h n K) (l : r ≤ t)
    (v : Frame a b c z) :
    ‖W.applyTo X a b (X c h) - z • (Complex.I • tension X h a b c)‖ ≤
      bandFactor K * loss n t 1 := by
  have y := invs_pos W.large
  have w := invs_pos W.positive
  have j := p.large
  rw [W.split E]
  refine (norm_sub_le _ _).trans ((add_le_add (W.drift_sum E p l v)
    (W.weighted (show 0 ≤ 9*K^3*K^2*invs n by positivity)
      (F:=fun j => X b (star (W.field j)) ◃ₘ X a (W.field j) ◃ₘ X c h)
      (fun i m => E.double_ad p.large _ _ _ (W.packet i m) p.slope y))).trans ?_)
  unfold bandFactor loss
  rw [Nat.cast_one]
  have q : 0 ≤ K^6*t*invs n := by positivity
  linarith only [q,congrArg (fun x : ℝ => 9*K^6*invs t*x) (invs_cancel W.large)]

end Magnets.Ward
