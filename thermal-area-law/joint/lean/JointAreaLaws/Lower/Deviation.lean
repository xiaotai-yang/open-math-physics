import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi

/-!
Summed squared differences along a family of paths. These inequalities
apply to arbitrary vector-valued amplitudes, including joint states with
extra registers.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Finset Real
variable {X E : Type} [Fintype X] [NormedAddCommGroup E]

def dev (f g : X → E) := ∑ x, ‖f x - g x‖ ^ 2

theorem dev_nn (f g : X → E) : 0 ≤ dev f g := sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem dev_self (f : X → E) : dev f f = 0 := by simp [dev]

theorem dev_symm (f g : X → E) : dev f g = dev g f := by
  exact sum_congr rfl fun _ _ => by rw [norm_sub_rev]

theorem dev_triangle (f g h : X → E) : dev f h ≤ 2 * (dev f g + dev g h) := by
  rw [dev,dev,dev,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (‖f i-g i‖ - ‖g i-h i‖), pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub (f i) (g i) (h i)) 2]

theorem dev_reindex (p : Equiv.Perm X) (f g : X → E) :
    dev (f ∘ p) (g ∘ p) = dev f g := Equiv.sum_comp p (fun x => ‖f x-g x‖^2)

theorem dev_sum {n : ℕ} (w : ℕ → X → E) :
    dev (w 0) (w n) ≤ n * ∑ i ∈ range n,dev (w i) (w (i+1)) := by
  unfold dev
  rw [sum_comm (s := range n),mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : ∑ i ∈ range n, (w i x - w (i+1) x) = w 0 x - w n x := by
    rw [← neg_sub,← sum_range_sub (fun i => w i x) n,← sum_neg_distrib];simp
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ))
    (fun i => ‖w i x - w (i+1) x‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm he).symm.trans_le
    (norm_sum_le _ _)) 2).trans h

/-- If every step may reindex its endpoint, the cost to a common target
still telescopes. -/
theorem dev_relay (f : ℕ → X → E) (p : ℕ → Equiv.Perm X) (n : ℕ) (a : E) :
    dev (f n) (fun _ => a) ≤ 2*((n:ℝ)* (∑ i ∈ range n,dev (f (i+1)) (f i ∘ p i)) +
      dev (f 0) (fun _ => a)) := by
  let e : ℕ → Equiv.Perm X := Nat.rec (motive := fun _ => Equiv.Perm X) (Equiv.refl _)
    (fun i E => E.trans (p i).symm)
  let g (i) := f i ∘ e i
  have he (i) : dev (g i) (g (i+1)) = dev (f (i+1)) (f i ∘ p i) := by
    rw [dev_symm,← dev_reindex (e (i+1)) (f (i+1)) (f i ∘ p i)]
    have h : f i ∘ p i ∘ e (i+1) = f i ∘ e i := by
      funext x
      change f i (p i ((p i).symm (e i x))) = _
      rw [Equiv.apply_symm_apply];rfl
    rw [Function.comp_assoc,h]
  have h := dev_sum (n := n) g
  simp_rw [he] at h
  rw [← dev_reindex (e n) (f n) (fun _ => a)]
  refine (dev_triangle _ (g 0) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ le_rfl
  exact (dev_symm (g n) (g 0)).trans_le h

def mean [NormedSpace ℝ E] (f : X → E) := (Fintype.card X : ℝ)⁻¹ • ∑ x,f x

theorem dev_mean [NormedSpace ℝ E] [Nonempty X] (f : X → E) :
    dev f (fun _ => mean f) ≤ (∑ x, ∑ y, ‖f x - f y‖^2) / Fintype.card X := by
  let n := (Fintype.card X : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hn,dev,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  have he : n • (f x - mean f) = ∑ y,(f x - f y) := by
    rw [mean,smul_sub,smul_smul,show n * (Fintype.card X : ℝ)⁻¹ = 1 from mul_inv_cancel₀ hn.ne',
      one_smul,sum_sub_distrib,sum_const,card_univ, Nat.cast_smul_eq_nsmul ℝ]
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (fun y => ‖f x-f y‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have hh := (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm he).trans_le (norm_sum_le _ _)) 2).trans hs
  rw [norm_smul,norm_of_nonneg hn.le,mul_pow] at hh
  apply le_of_mul_le_mul_left _ hn
  unfold n at *
  linarith

end JointAreaLaws.Lower
