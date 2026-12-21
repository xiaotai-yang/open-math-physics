import JointAreaLaws.Rotation

/-!
Successive moving averages on commuting cyclic axes. Each average gives a
uniform Lipschitz estimate on its own axis, preserves all previous estimates,
and adds at most width times the original total variation to the L¹ error.
-/
noncomputable section
namespace JointAreaLaws
open Finset
variable {X : Type} (s : Equiv.Perm X) (m : ℕ) (f g : X → ℝ)

def avg (x : X) := (∑ j ∈ range m, f (s^[j] x)) / m

theorem avg_range (hm : 0 < m) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : X) :
    avg s m f x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (hf _).1) (Nat.cast_nonneg _)
  · rw [avg, div_le_iff₀ (by positivity),one_mul]
    exact (sum_le_sum (s := range m) fun j _ => (hf (s^[j] x)).2).trans_eq (by simp)

theorem avg_new (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : X) :
    |avg s m f (s x) - avg s m f x| ≤ 1/m := by
  have he : ∑ j ∈ range m, (f (s^[j] (s x)) - f (s^[j] x)) = f (s^[m] x) - f x := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      Finset.sum_range_sub (fun j => f (s^[j] x)) m
  rw [avg,avg,← sub_div,← sum_sub_distrib,he,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith [(hf x).2,(hf (s^[m] x)).1],
    by linarith [(hf (s^[m] x)).2,(hf x).1]⟩

theorem avg_old (hm : 0 < m) (t : Equiv.Perm X) (hc : Function.Commute s t)
    (hf : ∀ x, |f (t x) - f x| ≤ 1/m) (x : X) :
    |avg s m f (t x) - avg s m f x| ≤ 1/m := by
  rw [avg,avg,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range m, (1:ℝ)/m := by
      apply sum_le_sum
      intro j _
      rw [(hc.iterate_left j) x]
      exact hf _
    _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div_cancel (by positivity)]

variable [Fintype X]

theorem shift_error {a : ℝ} (ha : ∑ x, |g (s x) - g x| ≤ a) (j : ℕ) :
    ∑ x, |f (s^[j] x) - g x| ≤ (∑ x, |f x - g x|) + j*a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ ∑ x, (|f (s^[j] (s x)) - g (s x)| + |g (s x) - g x|) :=
        sum_le_sum fun x _ => abs_sub_le _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib, Equiv.sum_comp s (fun x => |f (s^[j] x) - g x|),Nat.cast_succ]
        linarith

theorem avg_error (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (hg : ∑ x, |g (s x) - g x| ≤ a) :
    ∑ x, |avg s m f x - g x| ≤ (∑ x, |f x - g x|) + m*a := by
  have hp : 0 < (m:ℝ) := by positivity
  calc
    _ ≤ ∑ x, (∑ j ∈ range m, |f (s^[j] x) - g x|) / m := by
      refine sum_le_sum fun x _ => ?_
      have he : g x = (∑ _j ∈ range m, g x)/(m:ℝ) := by
        rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']
      unfold avg
      conv_lhs => rhs; rhs; rw [he]
      rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg hp.le]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,sum_comm,div_le_iff₀ hp]
      calc
        _ ≤ ∑ _j ∈ range m, ((∑ x, |f x-g x|) + m*a) := by
          refine sum_le_sum fun j hj => (shift_error s f g hg j).trans ?_
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (mem_range.mp hj).le) ha)
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

namespace Box
variable {D d : ℕ} (Λ : Box D d)

theorem smooth_axes (A : Λ.Region) {m : ℕ} (hm : 0 < m) (J : Finset (Fin D)) :
    ∃ g : Λ.Point → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ i ∈ J, ∀ x, |g (Λ.shift i x) - g x| ≤ 1/m) ∧
      ∑ x, |g x - Λ.light A x| ≤ J.card * (m * ((Λ.boundary A:ℝ)*3)) := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Λ.light A,fun x => ?_,by simp,by simp⟩
    unfold light
    split <;> norm_num
  | @insert i J hi ih =>
    obtain ⟨f,hf,hg,he⟩ := ih
    refine ⟨avg (Λ.shift i) m f,avg_range _ _ _ hm hf,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact avg_new _ _ _ hf
      exact avg_old _ _ _ hm _ (Λ.shift_commute _ _) (hg j hj)
    · rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
      exact (avg_error _ _ _ _ hm (by positivity) (Λ.light_variation A i)).trans
        (add_le_add he le_rfl)

end Box
end JointAreaLaws
