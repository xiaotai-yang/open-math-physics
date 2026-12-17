import Gibbs.Open3.LogSupport

/-! # Analyticity and elementary bounds before extracting the small factors -/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T : Finset α}
  {z p m : α → ℝ} {w : Finset α → ℂ} {v : ℂ → Finset α → ℂ} {s : ℂ}

omit [DecidableEq α] in
lemma diff_sum (d : ∀ U ⊆ S, DifferentiableAt ℂ (fun t => v t U) s)
    (i : T ⊆ S) : DifferentiableAt ℂ (fun t => Z (v t) T) s := by
  unfold Z
  exact DifferentiableAt.fun_sum fun U u => d U ((mem_powerset.mp u).trans i)

lemma Safe.diff_log (a : Safe G S z p m (v s))
    (d : ∀ U ⊆ S, DifferentiableAt ℂ (fun t => v t U) s) :
    DifferentiableAt ℂ (fun t => logZ (v t) S) s := by
  unfold logZ incr
  apply DifferentiableAt.fun_sum
  intro x i
  have l := upto_sub S x
  have u := (erase_subset x _).trans l
  exact ((diff_sum d l).div (diff_sum d u) (a.ne u)).clog ((a.shrink l).slit (mem_upto i))

theorem Safe.diff_coeff (a : Safe G S z p m (v s))
    (d : ∀ U ⊆ S, DifferentiableAt ℂ (fun t => v t U) s) :
    DifferentiableAt ℂ (fun t => coeff (v t) S) s := by
  unfold coeff Mask.part
  exact DifferentiableAt.fun_sum fun T _ =>
    ((a.shrink (show S \ T ⊆ S from sdiff_subset)).diff_log
      (fun U i => d U (i.trans sdiff_subset))).const_smul _

theorem Safe.coarse (a : Safe G S z p m w) : ‖coeff w S‖ ≤ 4 ^ S.card := by
  have b : (S.card : ℝ) ≤ 2 ^ S.card := by
    exact_mod_cast (Nat.lt_two_pow_self (n := S.card)).le
  have l (U : Finset α) : ‖((-1 : ℝ)^U.card) • logZ w (S \ U)‖ ≤ 2 ^ S.card := by
    rw [Complex.real_smul,norm_mul,Complex.norm_real,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (a.shrink sdiff_subset).norm.trans
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans b)
  unfold coeff Mask.part
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun U _ => l U).trans
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_pow,show (2:ℝ)*2 = 4 by norm_num]

lemma Safe.real_log (a : Safe G S z p m w) (v : ∀ T ⊆ S, (w T).im = 0) :
    (logZ w S).im = 0 := by
  have e (T) (i : T ⊆ S) : ∃ u : ℝ, 0 < u ∧ Z w T = u := by
    refine ⟨_,(a.shrink i).positive (fun _ j => v _ (j.trans i)),?_⟩
    refine Complex.ext ?_ ?_
    · rfl
    rw [Z,Complex.im_sum,Complex.ofReal_im]
    exact sum_eq_zero fun _ j => v _ ((mem_powerset.mp j).trans i)
  rw [logZ,Complex.im_sum]
  apply sum_eq_zero
  intro x _
  obtain ⟨u,h,k⟩ := e _ (upto_sub S x)
  obtain ⟨r,j,l⟩ := e _ ((erase_subset x _).trans (upto_sub S x))
  rw [incr,k,l,← Complex.ofReal_div,← Complex.ofReal_log (div_pos h j).le,Complex.ofReal_im]

lemma Safe.real_coeff (a : Safe G S z p m w) (v : ∀ T ⊆ S, (w T).im = 0) :
    (coeff w S).im = 0 := by
  rw [coeff,Mask.part,Complex.im_sum]
  refine sum_eq_zero fun T _ => ?_
  have h := (a.shrink (show S \ T ⊆ S from sdiff_subset)).real_log
    (fun _ j => v _ (j.trans sdiff_subset))
  rw [← Complex.coe_smul,smul_eq_mul,Complex.im_ofReal_mul,h,mul_zero]

end Gibbs.Open3.Gas
