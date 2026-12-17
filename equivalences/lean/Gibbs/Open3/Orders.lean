import Gibbs.Open3.Blaschke

/-! # A finite list recording all zeros with their analytic orders -/
noncomputable section
open Real Metric Filter
open scoped ComplexConjugate Classical Topology
namespace Gibbs.Open3.Zeros
variable {f g : ℂ → ℂ} {x z : ℂ} {A B C K L T : ℝ} {M : Multiset ℂ}

/-- Recording the order at *every* point of the open disk rules out missing
zeros, including zeros of high order. No restriction on the boundary. -/
structure Records (f : ℂ → ℂ) (M : Multiset ℂ) : Prop where
  inside : ∀ z ∈ M, ‖z‖ < 9/2
  order : ∀ z : ℂ, ‖z‖ < 9/2 → analyticOrderAt f z = (M.count z : ℕ∞)

lemma order_linear (x z : ℂ) :
    analyticOrderAt (fun y : ℂ => y - x) z = if z = x then 1 else 0 := by
  split
  · subst z
    apply AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · exact analyticAt_id.sub analyticAt_const
    · exact sub_self _
    · rw [((hasDerivAt_id' x).sub_const x).deriv]
      exact one_ne_zero
  next h => exact analyticOrderAt_eq_zero.mpr (.inr (sub_ne_zero.mpr h))

lemma peel_order (i : ‖x‖ < 9/2) (a : DifferentiableOn ℂ f (ball 0 5))
    (e : f x = 0) (j : ‖z‖ < 9/2) :
    analyticOrderAt f z = (if z = x then 1 else 0) + analyticOrderAt (peel x f) z := by
  have k : z ∈ ball (0:ℂ) 5 := mem_ball_zero_iff.mpr (by linarith)
  have n : reflect x z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (reflect_gt i (j.trans (by norm_num [rim]))))
  have eq : reflect x * f = (fun y : ℂ => y - x) * peel x f := funext fun y => (peel_eq e y).symm
  have r : AnalyticAt ℂ (reflect x) z :=
    (show DifferentiableOn ℂ (reflect x) (ball 0 5) by unfold reflect;fun_prop).analyticOnNhd
      isOpen_ball z k
  have u := congrArg (fun g : ℂ → ℂ => analyticOrderAt g z) eq
  dsimp only at u
  have w : AnalyticAt ℂ (fun y : ℂ => y - x) z := analyticAt_id.sub analyticAt_const
  rw [analyticOrderAt_mul r (a.analyticOnNhd isOpen_ball z k),
    analyticOrderAt_eq_zero.mpr (.inr n),zero_add,
    analyticOrderAt_mul w ((peel_diff i a).analyticOnNhd isOpen_ball z k),order_linear] at u
  exact u

lemma empty_records (n : ∀ z : ℂ, ‖z‖ < 9/2 → f z ≠ 0) : Records f 0 := by
  refine ⟨by simp,fun z i => ?_⟩
  rw [analyticOrderAt_eq_zero.mpr (.inr (n z i)),Multiset.count_zero,Nat.cast_zero]

lemma Records.cons (i : ‖x‖ < 9/2) (a : DifferentiableOn ℂ f (ball 0 5))
    (e : f x = 0) (h : Records (peel x f) M) : Records f (x ::ₘ M) := by
  constructor
  · intro y u
    rcases Multiset.mem_cons.mp u with rfl | v
    · exact i
    exact h.inside y v
  intro z j
  rw [peel_order i a e j,h.order z j]
  by_cases u : z = x
  · rw [if_pos u,u,Multiset.count_cons_self,Nat.cast_add,Nat.cast_one,add_comm]
  rw [if_neg u,zero_add,Multiset.count_cons_of_ne u]

lemma Records.zero (a : Records f M) (i : z ∈ M) : f z = 0 := by
  apply apply_eq_zero_of_analyticOrderAt_ne_zero
  rw [a.order z (a.inside z i)]
  exact_mod_cast (Multiset.count_pos.mpr i).ne'

end Gibbs.Open3.Zeros
