import Gibbs.Dilute.Nonzero
import Gibbs.Mask.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.SetTheory.Cardinal.Order

/-!
# A logarithm of a finite subset sum

The reserve already gives a deletion bound. We use the same payment to put
each successive ratio in the closed disk of radius one half about one. This
chooses a logarithm even when the entire partition function winds around zero.
-/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B : Finset α}
  {z p m : α → ℝ} {w : Finset α → ℂ} {x : α}

structure Safe (G : Graph α) (S : Finset α) (z p m : α → ℝ)
    (w : Finset α → ℂ) : Prop where
  reserve : Reserve G S z p m
  factors : Factors G S w
  major : Major S w z
  unit : w ∅ = 1

lemma Safe.shrink (a : Safe G S z p m w) (i : T ⊆ S) : Safe G T z p m w :=
  ⟨a.reserve.shrink i,a.factors.shrink i,a.major.shrink i,a.unit⟩

lemma Safe.ne (a : Safe G S z p m w) (i : T ⊆ S) : Z w T ≠ 0 :=
  (a.reserve.shrink i).nonzero (a.factors.shrink i) (a.major.shrink i)
    (by rw [a.unit];exact one_ne_zero)

lemma Safe.deletion (a : Safe G S z p m w) (i : x ∈ S) :
    ‖Z w S - Z w (S.erase x)‖ ≤ p x / 2 * ‖Z w (S.erase x)‖ := by
  have b := a.shrink (erase_subset x S)
  have h := b.reserve.control b.factors b.major
  rw [a.factors.peel x,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (a.reserve.payment i) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun C u => ?_
  obtain ⟨s,_,j⟩ := mem_roots.mp u
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (a.major _ s) (h.2 _ (far_erase j)) (norm_nonneg _)
    (prod_nonneg fun _ v => a.reserve.nonneg _ (s v))

lemma Safe.ratio (a : Safe G S z p m w) (i : x ∈ S) :
    ‖Z w S / Z w (S.erase x) - 1‖ ≤ p x / 2 := by
  have e := a.ne (erase_subset x S)
  rw [div_sub_one e,norm_div,div_le_iff₀ (norm_pos_iff.mpr e)]
  exact a.deletion i

lemma Safe.half (a : Safe G S z p m w) (i : x ∈ S) :
    ‖Z w S / Z w (S.erase x) - 1‖ ≤ 1/2 :=
  (a.ratio i).trans (div_le_div_of_nonneg_right (a.reserve.small x i) (by norm_num))

lemma Safe.slit (a : Safe G S z p m w) (i : x ∈ S) :
    Z w S / Z w (S.erase x) ∈ Complex.slitPlane := by
  simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one
    ((a.half i).trans_lt (by norm_num))

lemma Safe.log_bound (a : Safe G S z p m w) (i : x ∈ S) :
    ‖Complex.log (Z w S / Z w (S.erase x))‖ ≤ p x := by
  have e := Complex.norm_log_one_add_half_le_self (a.half i)
  rw [add_sub_cancel] at e
  linarith [a.ratio i,a.reserve.active x i]

/-- A real weight may have negative coefficients. Nonvanishing throughout
the deletion sequence still makes its sum strictly positive. -/
theorem Safe.positive (a : Safe G S z p m w) (v : ∀ T ⊆ S, (w T).im = 0) :
    0 < (Z w S).re := by
  induction S using strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|⟨x,i⟩
    · rw [e,Z_empty,a.unit,Complex.one_re]
      exact zero_lt_one
    have k := ih _ (erase_ssubset i) (a.shrink (erase_subset _ _))
      (fun T j => v T (j.trans (erase_subset _ _)))
    have u : (Z w (S.erase x)).im = 0 := by
      rw [Z,Complex.im_sum]
      exact sum_eq_zero fun T j => v T ((mem_powerset.mp j).trans (erase_subset _ _))
    have h : ‖Z w (S.erase x)‖ = (Z w (S.erase x)).re := by
      have g : ((Z w (S.erase x)).re : ℂ) = Z w (S.erase x) := Complex.ext rfl u.symm
      exact (congrArg norm g).symm.trans (Complex.norm_of_nonneg k.le)
    have j := a.deletion i
    rw [h] at j
    have y := (Complex.abs_re_le_norm _).trans j
    rw [Complex.sub_re] at y
    nlinarith [(abs_le.mp y).1,a.reserve.small x i]

end Gibbs.Open3.Gas
