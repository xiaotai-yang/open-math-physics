import Gibbs.Open3.Window
import Gibbs.Open3.Compare

/-! # Cofinal slabs whose gain beats the boundary comparison cost -/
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

def multiplier (e : Economy d) :=
  (9*e.K + 2*e.W + 7)*((pitch e.T:ℝ)+1)

lemma multiplier_pos (e : Economy d) : 0 < multiplier e :=
  mul_pos (by linarith [e.Kpos,e.Wpos]) (by positivity)

lemma extensive (ξ : Frame d) (a : 10 ≤ α) (u : (pitch e.T:ℝ) ≤ height n)
    (j : 1 ≤ Q) (k : 108*Q*multiplier e < height n) :
    let q := extent e.T α n
    let S := physical ξ n (lengthAt α n)
    Q*S.m*penalty e (S.side S.edges).card <
      (↑(posts ξ e.T n q).card:ℝ) * exp (-(α+1)*S.m) / 4 := by
  intro q S
  have v : (0:ℝ) < height n := lt_of_lt_of_le zero_lt_one (height_one _)
  have f : (0:ℝ) < q := by exact_mod_cast extent_pos a u
  have m := penalty_width e ξ (extent_pos a u)
  change penalty e (S.side S.edges).card ≤ multiplier e * height n * q at m
  change Q*height n*_ < _ * exp (-(α+1)*height n) / 4
  rw [posts_card,Nat.cast_mul,← sq]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (mul_nonneg (by linarith) v.le)) ?_
  have o : Q*multiplier e*(height n:ℝ)^2*4 < exp (height n) := by
    linarith [mul_lt_mul_of_pos_right k (pow_pos v 2),cubic v.le]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (extent_gain a u)
    (by norm_num : (0:ℝ) ≤ 4))
  change _ < (q:ℝ)*exp (height n) / 4
  linarith [mul_lt_mul_of_pos_left o f]

structure Instance (e : Economy d) (α : ℝ) (S : Slab d) (n : ℕ) (C : Region d) : Prop where
  layout : Layout S e.T n C
  fits : e.FitsBox S.sites n

def Beats (e : Economy d) (α : ℝ) (S : Slab d) (C : Region d) (Q : ℝ) : Prop :=
  Q*S.m*penalty e (S.side S.edges).card < (C.card:ℝ) * exp (-(α+1)*S.m) / 4

theorem Window.cofinal (w : Window e α) (ξ : Frame d) (N Q : ℝ) :
    ∃ (S : Slab d) (n : ℕ) (C : Region d), Instance e α S n C ∧
      N ≤ S.m ∧ Beats e α S C (max 1 Q) := by
  obtain ⟨n,k⟩ := exists_nat_gt (max (max (pitch e.T : ℝ) N) (108*max 1 Q*multiplier e))
  have h := k.trans_le ((le_add_of_nonneg_right zero_le_one).trans (height_ge n))
  have j := (le_max_left _ _).trans h.le
  refine ⟨physical ξ n (lengthAt α n),n,posts ξ e.T n (extent e.T α n),
    ⟨layout _ _ (tall w.large _),w.fits ξ ((le_max_left _ _).trans j)⟩,
    (le_max_right _ _).trans j,?_⟩
  exact extensive ξ w.large ((le_max_left _ _).trans j) (le_max_left 1 Q) ((le_max_right _ _).trans_lt h)

variable {H : Bath S.sites} {D : ℂ → Sensor S.sites}
  {gₜ : Gas.Parameters d 50 (2*size e.T)}

theorem Beam.beats (a : Beam S S.edges C e gₜ α H D)
    (v : Beats e α S C (max 1 Q)) :
    penalty e (S.side S.edges).card ≤ award C e.T H D α ∧
      Q*S.m*penalty e (S.side S.edges).card < award C e.T H D α := by
  have h := lt_of_lt_of_le v a.volume
  have i : 1 ≤ (S.m:ℝ) := by exact_mod_cast (show 1 ≤ S.m by have := a.high;omega)
  have p := (penalty_pos e (S.side S.edges).card).le
  exact ⟨(le_mul_of_one_le_left p (one_le_mul_of_one_le_of_one_le
    (le_max_left _ _) i)).trans h.le,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Nat.cast_nonneg _)) p) h⟩

end Slab
end Gibbs.Open3
