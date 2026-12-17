import Gibbs.Open3.FluxDifference

/-! # The unique plaquette at maximal horizontal displacement -/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}
namespace Propagation
variable {i : Fin d} {l : ℤ} {ε : ℝ}
open Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge
open Gibbs.Open3.Slab
variable {W : Box d} {I : Finset (Fin d)} {p q : Site d} {j : Fin d} {c : ℂ}
  {f g : Bits Λ → ℂ}

def contribution (W : Box d) (I : Finset (Fin d)) (p : Site d) (s : Bits Λ) :=
  penaltyBit (flux W I s p)

def walls (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) :=
  ∑ p ∈ Λ, contribution W I p s

lemma walls_eq (s : Bits Λ) :
    (((code W I Λ).read s).card:ℂ) = walls W I s :=
  count_filter Λ (flux W I s)

lemma no_change (k : p i < x.val i) (j : forward i p ≠ x.val) :
    change (contribution W I p) x s = 0 := by
  rw [change,contribution,contribution,flux_before k j,sub_self]

lemma same_change (u : SameRight i l s t) (k : l+1 < p i) (x : Λ) :
    change (contribution W I p) x s = change (contribution W I p) x t := by
  rw [change,change,contribution,contribution,contribution,contribution,flux_after u k,
    flux_after (u.flip x) k]

lemma walls_short : Limited (Λ := Λ) i (walls W I) := by
  intro l x k s t e
  rw [change,change,walls,walls,walls,walls,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : l+1 < p i
  · exact same_change e h x
  have b : forward i p ≠ x.val := fun f => by have := congrFun f i;rw [forward_pos] at this;omega
  exact (no_change (W := W) (I := I) (s := s) (by omega : p i < x.val i) b).trans
    (no_change (s := t) (by omega) b).symm

lemma forward_inj (i : Fin d) : Function.Injective (forward i) := by
  intro p q e
  funext j
  have t := congrFun e j
  by_cases a : j = i
  · subst j
    rw [forward_pos,forward_pos] at t
    exact add_right_cancel t
  rwa [forward,forward,update_of_ne a,update_of_ne a] at t

lemma bit_change {a b c d : LineValue} (l : a ≠ b) (u : c ≠ a) (v : d ≠ b) :
    penaltyBit a - penaltyBit c ≠ penaltyBit b - penaltyBit d := by
  rcases zero_or_one a with rfl|rfl <;> rcases zero_or_one b with rfl|rfl <;>
    rcases zero_or_one c with rfl|rfl <;> rcases zero_or_one d with rfl|rfl <;>
    norm_num [penaltyBit] at *

structure Link (W : Box d) (I : Finset (Fin d)) (i : Fin d) (p : Site d) (x y : Λ) : Prop where
  member : p ∈ Λ
  axis : i ∈ I
  odd : (W i).edge (p i)
  low : backward i p = x.val
  high : forward i p = y.val
  left : isEdge W I x.val
  right : isEdge W I y.val

namespace Link
variable (e : Link W I i p x y)
include e

lemma reach : y.val i = x.val i + 2 := by
  rw [← e.low,← e.high,forward_pos,backward_pos]
  omega

lemma different (u : SameRight i (x.val i) s t) (m : s x ≠ t x) :
    change (contribution W I p) y s ≠ change (contribution W I p) y t :=
  bit_change (left_detect e.axis e.odd e.low e.left u m)
    (right_detect e.axis e.odd e.high e.right s) (right_detect e.axis e.odd e.high e.right t)

lemma other (k : q ≠ p) (u : SameRight i (x.val i) s t) :
    change (contribution W I q) y s = change (contribution W I q) y t := by
  by_cases h : x.val i+1 < q i
  · exact same_change u h y
  have j : forward i q ≠ y.val := fun a => k (forward_inj i (a.trans e.high.symm))
  have b : q i < y.val i := by rw [e.reach];omega
  rw [no_change b j,no_change b j]

theorem coupled : Coupled i (walls W I) x y := by
  intro s t u m
  have f (a : Bits Λ) :
      change (walls W I) y a = change (contribution W I p) y a +
        ∑ q ∈ Λ.erase p, change (contribution W I q) y a := by
    rw [change,walls,walls,← sum_sub_distrib,← add_sum_erase _ _ e.member]
    rfl
  rw [f,f,sum_congr (s₁ := Λ.erase p) rfl (fun _ k => e.other (mem_erase.mp k).1 u)]
  exact fun a => e.different u m (add_right_cancel a)

end Link
end Propagation
end Gibbs.Open3
