import Gibbs.Open3.Gain
import Gibbs.Open3.ExceptionBound

/-! # Almost every sufficiently weak fixed boundary coefficient works -/
noncomputable section
open Real Metric Filter MeasureTheory
open scoped ENNReal Classical
namespace Gibbs.Open3
variable {d n : ℕ} {K A L Γ B m c b ρ : ℝ} {E : Set ℝ} {F : ℂ → ℂ → ℂ}

open Interpolation Slab
namespace Construction
variable (s : Construction d)

def exceptionalSet (ρ : ℝ) (n : ℕ) := {b : ℝ | |b| ≤ ρ ∧ ¬ s.High n b}

lemma loss_ge (n : ℕ) : 1 ≤ s.loss n := by
  have h : 0 ≤ 9*s.g.e.K+2*s.g.e.W+3 := by linarith [s.g.e.Kpos,s.g.e.Wpos]
  unfold loss penalty
  linarith [mul_nonneg h (Nat.cast_nonneg (α := ℝ) ((s.box n).side (s.box n).edges).card)]

lemma loss_bound (v : (pitch s.g.e.T:ℝ) ≤ height n) :
    s.loss n ≤ Slab.multiplier s.g.e * exp (height n) * exp ((s.g.α+3)*height n) := by
  have b : s.loss n ≤ Slab.multiplier s.g.e * height n * extent s.g.e.T s.g.α n :=
    penalty_width _ _ (extent_pos s.g.large v)
  have t := Slab.multiplier_pos s.g.e
  exact b.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith [add_one_le_exp (height n:ℝ)]) t.le)
    (extent_upper s.g.large _ n) (Nat.cast_nonneg _) (by positivity))

def constant := 13*Slab.multiplier s.g.e*(2*(4*s.g.e.K))
def exponent := s.g.α+5

lemma constant_pos : 0 < s.constant := by
  have := Slab.multiplier_pos s.g.e
  have := zero_lt_one.trans_le s.g.e.Kpos
  unfold constant
  positivity

lemma tail (v : (pitch s.g.e.T:ℝ) ≤ height n) :
    Interpolation.count (s.loss n) * (2*spacing s.g.e.K s.exponent (height n)) ≤
      s.constant * exp (-n) := by
  have j := zero_lt_one.trans_le s.g.e.Kpos
  have h := count_le (s.loss_ge n)
  have l := s.loss_bound v
  unfold spacing
  refine (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left l (by norm_num)))
    (by positivity : 0 ≤ 2*(4*s.g.e.K/exp (s.exponent*height n)))).trans ?_
  have a : (n:ℝ) ≤ height n :=
    (le_add_of_nonneg_right zero_le_one).trans (height_ge n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg a)) s.constant_pos.le)
  have e : exp (height n) * exp ((s.g.α+3)*height n) / exp (s.exponent*height n) =
      exp (-height n) := by
    rw [← exp_add,← exp_sub,exponent]
    congr 1
    ring
  rw [← e,constant]
  exact le_of_eq (by ring)

lemma measure_bound (j : ρ ≤ 1/4) :
    ∀ᶠ n in atTop, volume (s.exceptionalSet ρ n) ≤ ENNReal.ofReal (s.constant*exp (-n)) := by
  filter_upwards [s.pitch_eventually,s.dominates (13*s.exponent+10)] with n u h
  obtain ⟨a,Γ,v⟩ := h
  have q := v.pressure (s.linear n)
  have c : 0 < s.exponent := by unfold exponent;linarith [s.g.large]
  apply le_trans _ (ENNReal.ofReal_le_ofReal (s.tail u))
  exact q.exceptional (height_one n) c s.g.e.Kpos (s.loss_ge n)
    a (fun _ i => i.1.trans j) (fun _ i => i.2)

theorem generic_high (j : ρ ≤ 1/4) :
    ∀ᵐ b : ℝ, |b| ≤ ρ → ∀ᶠ n in atTop, s.High n b := by
  filter_upwards [summable_exceptions s.constant_pos (s.measure_bound j)] with b h
  intro i
  filter_upwards [h] with n l
  exact Classical.byContradiction fun t => l ⟨i,t⟩

theorem generic_hits (j : ρ ≤ 1/4) (k : ρ ≤ s.ε/2) :
    ∀ᵐ b : ℝ, |b| ≤ ρ → ∀ᶠ n in atTop, ∃ z : ℂ, s.Hit n b z := by
  filter_upwards [s.generic_high j] with b h
  intro i
  filter_upwards [h i,s.dominates (cost s.g.e.K growth),s.hits] with n r t u
  obtain ⟨a,Γ,v⟩ := t
  obtain ⟨z,p,f⟩ := (v.pressure (s.linear n)).at_side growth_ge (height_one n) a
    (i.trans (j.trans (by norm_num))) r
  exact ⟨z,u b (i.trans k) z p ((div_eq_zero_iff.mp f).resolve_right
    (v.nonzero z (mem_ball_zero_iff.mpr p)))⟩

end Construction
end Gibbs.Open3
