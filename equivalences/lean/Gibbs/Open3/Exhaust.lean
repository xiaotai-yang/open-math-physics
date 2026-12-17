import Gibbs.Open3.Peeling
import Gibbs.Open3.Obstruction

/-! # Two-sided count on the open disk of radius 9/2 -/
noncomputable section
open Real Metric Filter
open scoped ComplexConjugate Classical Topology
namespace Gibbs.Open3.Zeros
variable {f g : ℂ → ℂ} {x z : ℂ} {A B C K L T : ℝ} {M : Multiset ℂ}

namespace Bounds

/-- The budget at zero increases by 1/19 on the logarithmic scale at
each division. It must stay below the bound on the outer circle. -/
lemma exhaust (n : ℕ) (h : Bounds f L T B A) (u : B < T + n/19) :
    ∃ (M : Multiset ℂ) (g : ℂ → ℂ), Records f M ∧
      Bounds g (L+12*M.card) (T+M.card/19) B A ∧
      ∀ z : ℂ, ‖z‖ < 9/2 → g z ≠ 0 := by
  induction n generalizing f L T with
  | zero =>
    rw [Nat.cast_zero,zero_div,add_zero] at u
    exact (h.budget.not_gt u).elim
  | succ n ih =>
    by_cases q : ∀ z : ℂ, ‖z‖ < 9/2 → f z ≠ 0
    · exact ⟨0,f,empty_records q,by simpa using h,q⟩
    push Not at q
    obtain ⟨x,i,e⟩ := q
    rw [Nat.cast_succ] at u
    obtain ⟨M,g,r,b,w⟩ := ih (h.next i e) (by linarith)
    refine ⟨x ::ₘ M,g,r.cons i h.diff e,?_,w⟩
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    convert b using 1 <;> ring

/-- Once the disk has no more zeros, its remaining growth is bounded
by the small-disk estimate through analytic continuation. -/
lemma residual (h : Bounds f L T (C*A) A) (k : 1 ≤ C) (p : 0 < L) (q : -L ≤ T)
    (v : ∀ z : ℂ, ‖z‖ < 9/2 → f z ≠ 0) (K : ℝ) : A ≤ cost K (2*C) * L := by
  by_contra! j
  have w : L < A := lt_of_le_of_lt (le_mul_of_one_le_left p.le
    (by linarith [cost_two K (2*C)])) j
  have t : L ≤ C*A := w.le.trans (le_mul_of_one_le_left (p.trans w).le k)
  have r : cost K (2*C)*1*L < A := by simpa using j
  have g := path_gap (by linarith : 1 ≤ 2*C) (le_refl _) p r
  obtain ⟨z,a,e⟩ := path_zero_radius (f := f) (R := 9/2) (D := C*A)
    (by norm_num) (by linarith) p (by linarith) g
    (h.diff.mono (ball_subset_ball (by norm_num))) ((exp_le_exp.mpr q).trans h.base) h.small
    (fun _ i => h.large (mem_ball_zero_iff.mp i)) h.far
  exact v z a e

end Bounds

def lower (K C : ℝ) := (24 * cost K (2*C))⁻¹
def upper (C : ℝ) := 19*(C+1)

lemma lower_pos (K C : ℝ) : 0 < lower K C :=
  inv_pos.mpr (by linarith [cost_two K (2*C)])

lemma upper_pos (k : 1 ≤ C) : 0 < upper C := by unfold upper; linarith

theorem Bounds.count (h : Bounds f L (-L) (C*A) A) (k : 1 ≤ C) (p : 0 < L)
    (j : 2 * cost K (2*C) * L < A) :
    ∃ M : Multiset ℂ, Records f M ∧ lower K C*A ≤ M.card ∧ (M.card:ℝ) ≤ upper C*A := by
  obtain ⟨n,b⟩ := exists_nat_gt (19*(C*A+L))
  obtain ⟨M,g,r,a,w⟩ := h.exhaust n (by linarith)
  have u := Nat.cast_nonneg (α := ℝ) M.card
  have t := a.residual k (by linarith) (by linarith) w K
  have d := cost_two K (2*C)
  have l : L ≤ A := le_trans (le_mul_of_one_le_left p.le (by linarith)) j.le
  refine ⟨M,r,?_,?_⟩
  · rw [lower,inv_mul_le_iff₀ (by linarith : 0 < 24*cost K (2*C))]
    linarith
  unfold upper
  linarith [a.budget]

end Gibbs.Open3.Zeros
