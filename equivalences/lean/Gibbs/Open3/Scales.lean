import Gibbs.Open3.Cofinal

/-! # Choosing the defect and mask thresholds in a noncircular order -/
noncomputable section
open Finset Real Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
open Bath Slab
variable {d T n : ℕ} {Λ E C : Region d} {S U : Slab d}
  {α B M N Q : ℝ} {e : Economy d} {w : ℂ}

structure Scales (d : ℕ) where
  e : Economy d
  α : ℝ
  aux : Gas.Parameters d 50 (2*size e.T)
  window : Slab.Window e α
  small : aux.η ≤ 1/200
  field : exp (-α+1) ≤ e.g.activity/4
  δ : ℝ
  pos : 0 < δ
  ordinary : δ ≤ e.g.activity
  fast : δ ≤ e.fast.activity
  reciprocal : δ ≤ Tube.budget aux.activity (exp (α+1)) 5
  tiny : exp (-e.K) ≤ δ
  checks : exp (-e.K) ≤ aux.activity

theorem scales (d : ℕ) : Nonempty (Scales d) := by
  obtain ⟨c⟩ := Polymer.scale d 50 480
  let g : Gas.Parameters d 50 480 :=
    ⟨c,by decide,2,by norm_num,1,zero_lt_one,le_rfl⟩
  let α := max 10 (1-log (g.activity/4))
  have l : 10 ≤ α := le_max_left _ _
  have m : exp (-α+1) ≤ g.activity/4 := by
    have t : 1-log (g.activity/4) ≤ α := le_max_right _ _
    rw [← le_log_iff_exp_le (div_pos g.activity_pos (by norm_num))]
    linarith
  let b := exponent d α
  have v : 0 < b := exponent_pos _ l
  let f : Gas.Parameters d 50 480 := ⟨c,by decide,b,v.le,1,zero_lt_one,le_rfl⟩
  obtain ⟨T,u⟩ := exists_nat_gt b
  obtain ⟨W,w,y⟩ := toll d (charge T)
  obtain ⟨a⟩ := Polymer.scale d 50 (2*size T)
  let h : Gas.Parameters d 50 (2*size T) :=
    ⟨a,by unfold size; omega,0,le_rfl,1/200,by norm_num,by norm_num⟩
  let r := Tube.budget h.activity (exp (α+1)) 5
  have i : 0 < r := Tube.budget_pos _ h.activity_pos (one_le_exp (by linarith))
  let δ := min (min g.activity f.activity) r
  have k : 0 < δ := lt_min (lt_min g.activity_pos f.activity_pos) i
  let K := max (max 1 (2*(2*W+2))) (max (2*(b-log c.s+1)) (-log (min δ h.activity)))
  have h₁ : max 1 (2*(2*W+2)) ≤ K := le_max_left _ _
  have h₂ : max (2*(b-log c.s+1)) (-log (min δ h.activity)) ≤ K := le_max_right _ _
  have z : exp (-K) ≤ min δ h.activity := by
    rw [← le_log_iff_exp_le (lt_min k h.activity_pos)]
    linarith [(le_max_right _ _).trans h₂]
  let e : Economy d :=
    ⟨T,g,f,W,w,y,b,v.le,K,(le_max_left _ _).trans h₁,
      by linarith [(le_max_right _ _).trans h₁],by
        change b-log c.s ≤ K/2-1
        linarith [(le_max_left _ _).trans h₂]⟩
  exact ⟨e,α,h,⟨l,rfl,rfl,u.le,rfl⟩,le_rfl,m,δ,k,
    (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _,
    z.trans (min_le_left _ _),z.trans (min_le_right _ _)⟩

namespace Scales
variable (c : Scales d)

def t := exp (-c.α)
lemma large : 10 ≤ c.α := c.window.large
lemma t_pos : 0 < c.t := exp_pos _
lemma t_lt : c.t < 1 := exp_lt_one_iff.mpr (by linarith [c.large])
lemma t_le : c.t ≤ c.e.g.activity/4 :=
  le_trans (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)) c.field
lemma activity : c.e.g.activity ≤ 1 := c.e.g.activity_le.trans c.e.g.c.small
lemma δ_le : c.δ ≤ 1 := c.ordinary.trans c.activity

lemma small_mark (i : ‖w‖ ≤ exp (-c.α+1)) :
    (c.t + ‖w‖) / (1-c.t) ≤ c.e.g.activity := by
  apply (div_le_iff₀ (sub_pos.mpr c.t_lt)).mpr
  have j : c.t ≤ 1/2 := by linarith [c.t_le,c.activity]
  nlinarith [c.t_le,i.trans c.field,c.e.g.activity_pos]

end Scales
end Gibbs.Open3
