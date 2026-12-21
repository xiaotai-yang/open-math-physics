import JointAreaLaws.Lower.Hierarchy
import Mathlib.GroupTheory.Perm.Fin

/-!
The sum of fixed word counts over all permutations is a rising factorial.
Inserting a new slot either creates a new cycle with a free label or inserts
it in one of the old slots with a forced label. This controls the orbit
average on the diagonal, including words with repeated labels.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real Finset Equiv

variable {C : Type} [DecidableEq C] {n : ℕ}

def fixed (x : Fin n → C) (p : Equiv.Perm (Fin n)) : ℝ :=
  if x ∘ p = x then 1 else 0

omit [DecidableEq C] in
theorem fixed_insert (x : Fin (n+1) → C) (p : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    x ∘ ⇑(Perm.decomposeFin.symm (i,p)) = x ↔
    x i = x 0 ∧ (fun j : Fin n => x j.succ) ∘ p = (fun j => x j.succ) := by
  have hs (a : x i = x 0) (j : Fin n) : x (swap 0 i j.succ) = x j.succ := by
    by_cases e : j.succ = i
    · rw [e,swap_apply_right,a]
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) e]
  constructor
  · intro h
    have h0 : x i = x 0 := by simpa using congrFun h 0
    refine ⟨h0,?_⟩
    funext j
    simpa [hs h0] using congrFun h j.succ
  · rintro ⟨h0,h⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using h0
    · simpa [hs h0] using congrFun h k

variable [Fintype C]

def fixedTotal (C : Type) [DecidableEq C] [Fintype C] (n : ℕ) :=
  ∑ p : Equiv.Perm (Fin n), ∑ x : Fin n → C, fixed x p

theorem count_insert (p : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    ∑ x : Fin (n+1) → C, fixed x (Perm.decomposeFin.symm (i,p)) =
      (if i = 0 then (Fintype.card C:ℝ) else 1) * ∑ x : Fin n → C, fixed x p := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => C)).sum_comp,Fintype.sum_prod_type,
    sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fixed,fixed_insert,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  · by_cases h : x ∘ p = x
    · simp [fixed,fixed_insert,Fin.consEquiv_apply,h]
    · simp [fixed,fixed_insert,Fin.consEquiv_apply,h]

theorem count_succ (n : ℕ) : fixedTotal C (n+1) = (Fintype.card C+n:ℝ)*fixedTotal C n := by
  rw [fixedTotal,← Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [count_insert]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  simp [Fin.sum_univ_succ,fixedTotal]

theorem fixed_bound (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) :
    fixedTotal C n ≤ (Fintype.card C+n:ℝ)^n := by
  induction n with
  | zero => simp [fixedTotal,fixed]
  | succ n ih =>
    rw [count_succ,Nat.cast_succ,pow_succ']
    have hnn : 0 ≤ fixedTotal C n := sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by unfold fixed;split <;> norm_num
    exact mul_le_mul (by linarith) (ih.trans (pow_le_pow_left₀ (by positivity)
      (by linarith) _)) hnn (by positivity)

open scoped Matrix.Norms.L2Operator

theorem fixed_orbit :
    ∑ x : Fin n → C, orbit univ (fun y => if y = x then (1:ℂ) else 0) x = fixedTotal C n := by
  have h : perms (univ : Finset (Fin n)) = univ := by ext p; simp [acts]
  unfold orbit fixedTotal
  rw [h,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  unfold fixed
  by_cases e : x ∘ p = x <;> simp [e]

theorem smooth_trace [Nonempty C] (hn : Fintype.card C = n)
    {X : Op (Register n C)} (hs : Smooth univ 1 X) :
    (NormedSpace.exp (-X)).trace.re ≤ exp (17*n) := by
  let e (x : Fin n → C) := fun y => if y = x then (1:ℂ) else 0
  have h (x) : (NormedSpace.exp (-X)).diag x = (NormedSpace.exp (-X) *ᵥ e x) x := by
    simp [e,mulVec,dotProduct,mul_ite]
  rw [Matrix.trace,Complex.re_sum]
  simp_rw [h]
  refine (sum_le_sum (fun x _ => (Complex.re_le_norm _).trans (hs (e x) x))).trans ?_
  rw [← Finset.mul_sum,card_univ,Fintype.card_fin,div_one]
  have hf : ∑ x, orbit univ (e x) x = fixedTotal C n := fixed_orbit
  rw [hf, div_mul_eq_mul_div,mul_div_assoc]
  have he := fixed_bound C n
  rw [hn,← two_mul] at he
  calc
    _ ≤ exp (15*n) * exp (2*n) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact (div_le_div_of_nonneg_right he (by positivity)).trans (pow_div_factorial_le_exp _
        (by positivity) _)
    _ = _ := by rw [← exp_add]; congr 1;ring

end JointAreaLaws.Lower
