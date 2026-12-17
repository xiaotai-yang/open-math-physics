import Gibbs.Open3.SidePoint
import Gibbs.Open3.Fugacity
import Gibbs.Open3.Dimensions

/-! # The number of sites fits both exponential tail estimates -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Gibbs.Loop (Frame axes)
variable {ξ : Frame d} {q : ℕ} {p p' : ℕ × ℕ}

open Real
variable {α B M N Q : ℝ} {e : Economy d}

def exponent (d : ℕ) (α : ℝ) := (α+5)*1000*d+10

lemma exponent_pos (d : ℕ) (h : 10 ≤ α) : 0 < exponent d α := by
  have : 0 < α := by linarith
  unfold exponent
  positivity

lemma total_volume (ξ : Frame d) (h : 10 ≤ α) (v : (pitch T:ℝ) ≤ height n) :
    exp (-exponent d α * ((n:ℝ)+1)) * (physical ξ n (lengthAt α n)).sites.card
      ≤ exp (-10) := by
  refine (mul_le_mul_of_nonneg_left (volume ξ h v) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,height_real,exponent]
  linarith [Nat.cast_nonneg (α := ℝ) n]

structure Window (e : Economy d) (α : ℝ) : Prop where
  large : 10 ≤ α
  rate : e.g.a = 2
  fast : e.fast.a = exponent d α
  threshold : exponent d α ≤ e.T
  penalty : e.b = exponent d α

lemma Window.fits (w : Window e α) (ξ : Frame d) (v : (pitch e.T:ℝ) ≤ height n) :
    e.FitsBox (physical ξ n (lengthAt α n)).sites n := by
  have k := total_volume ξ w.large v
  have m : exp (-10) ≤ 1/2 := Open3.Tube.exp_small (by norm_num)
  refine ⟨⟨by rw [w.rate];norm_num,?_,?_⟩,?_⟩
  · have j : -(e.g.a - 1) * (↑(e.T * (n+1)):ℝ) ≤ -exponent d α * ((n:ℝ)+1) := by
      rw [w.rate]
      push_cast
      linarith [mul_le_mul_of_nonneg_right w.threshold (by positivity : 0 ≤ (n:ℝ)+1)]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr j) (Nat.cast_nonneg _)).trans k)
      zero_le_two) (by linarith)
  · rw [w.fast,Nat.cast_add,Nat.cast_one]
    linarith
  rw [w.penalty,Nat.cast_add,Nat.cast_one]
  exact k

lemma penalty_width (e : Economy d) (ξ : Frame d) {L : ℕ} (h : 0 < slots e.T n L) :
    let S := physical ξ n L
    penalty e (S.side S.edges).card ≤
      (9*e.K + 2*e.W + 7)*((pitch e.T:ℝ)+1)*height n*slots e.T n L := by
  intro S
  have j : ((S.side S.edges).card:ℝ) ≤ (S.w:ℝ)+1 := by exact_mod_cast side_card S
  have k := width_linear ξ h
  have l : 0 ≤ 9*e.K+2*e.W+7 := by linarith [e.Kpos,e.Wpos]
  have u := mul_le_mul_of_nonneg_left k l
  rw [mul_assoc _ _ (height n : ℝ),mul_assoc]
  refine le_trans ?_ u
  unfold penalty
  change _ ≤ _ * ((S.w:ℝ)+1)
  have p : 0 ≤ 9*e.K+2*e.W+3 := by linarith [e.Kpos,e.Wpos]
  linarith [mul_le_mul_of_nonneg_left j p,Nat.cast_nonneg (α := ℝ) S.w]

end Slab
end Gibbs.Open3
