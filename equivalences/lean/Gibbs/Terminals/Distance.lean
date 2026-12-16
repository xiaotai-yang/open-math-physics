import Gibbs.Terminals.Covariance
import Gibbs.Analysis.Absorb

/-! # A polynomial prefactor cannot hide the order-one covariance -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
namespace Gibbs.Terminals
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
open Matrix
open scoped Matrix.Norms.L2Operator

lemma cardinal (k : ℕ) (b : Bool) : (band k b).card ≤ width k := by
  have v := len_pos k
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ scale by have := at_least; omega) v.le
  rw [one_mul,← width_eq] at h
  apply card_image_le.trans
  rw [Int.card_Ico]
  omega

theorem decays {C c : ℝ} (h : 0 < C) (j : 0 < c) :
    ∃ k r : ℕ, r < width k ∧
      C * (band k false).card * (band k true).card * Real.exp (-c*r) ≤ 1/4 := by
  obtain ⟨A,p,q⟩ := bound_from_card (d := 2) h j 1
  obtain ⟨m,y⟩ := exp_eventually_small p (half_pos j) (show (0:ℝ) < 1/4 by norm_num)
  let k := m+1
  let r := width k - 1
  have u := width_grows k
  have a : m ≤ r := by unfold r;omega
  have l : (band k false).card * (band k true).card ≤ (2*(1*r)+1)^2 := by
    have o : width k ≤ 2*(1*r)+1 := by unfold r;omega
    rw [sq]
    exact Nat.mul_le_mul ((cardinal _ _).trans o) ((cardinal _ _).trans o)
  refine ⟨k,r,by unfold r;omega,?_⟩
  apply le_trans _ ((q r _ l).trans (y r a))
  rw [mul_assoc C]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) h.le) (Real.exp_pos _).le

theorem no_clusters (t : Strong K) : ¬ Clusters (family K) := by
  rintro ⟨C,c,h,j,l⟩
  obtain ⟨k,r,u,e⟩ := decays h j
  obtain ⟨A,B,x,y,v⟩ := correlated t k
  have o : device k K ∈ family K := ⟨k,rfl⟩
  have q := l _ o _ _ (band_sub k false) (band_sub k true) (present ..) (present ..) r (apart u) A B
  have w : (1:ℝ)/2 ≤ 1/4 :=
    v.trans (q.trans ((mul_le_of_le_one_right (by positivity) y).trans
      ((mul_le_of_le_one_right (by positivity) x).trans e)))
  norm_num at w

end Gibbs.Terminals
