import Gibbs.Dilute.Step
import Mathlib.Analysis.Complex.Basic

/-! # Finite nonvanishing test for a multiplicative complex weight -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

variable {p m z : α → ℝ} {w : Finset α → ℂ}

def Major {β : Type*} [Norm β] (S : Finset α) (w : Finset α → β) (z : α → ℝ) :=
  ∀ U ⊆ S, ‖w U‖ ≤ ∏ y ∈ U, z y

omit [DecidableEq α] in
lemma Major.shrink {β : Type*} [Norm β] {v : Finset α → β} (b : Major S v z)
    (u : T ⊆ S) : Major T v z :=
  fun A i => b A (i.trans u)

lemma Reserve.control (h : Reserve G S z p m) (f : Factors G S w) (k : Major S w z) :
    Paid p (fun T => ‖Z w T‖) S := by
  have q : Scales ℝ := fun r v => mul_nonneg r v
  induction S using strongInductionOn with
  | _ S ih =>
    have v : ∀ T ⊂ S, Paid p (fun U => ‖Z w U‖) T :=
      fun T j => ih T j (h.shrink j.1) (f.shrink j.1) (k.shrink j.1)
    apply h.paid (L := fun T => ‖Z w T‖) q (norm_nonneg _) v
    intro y i
    refine h.rate q y i (v _ (erase_ssubset i)) ?_
    dsimp only
    rw [f.peel y]
    apply le_trans (norm_le_norm_add_norm_sub
      (Z w (S.erase y) + ∑ C ∈ roots G S y, w C * Z w (far G S C)) (Z w (S.erase y)))
    rw [add_sub_cancel_left]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun C a => ?_))
    rw [norm_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (k C (mem_roots.mp a).1) (norm_nonneg _)

theorem Reserve.nonzero (h : Reserve G S z p m) (f : Factors G S w) (k : Major S w z)
    (e : w ∅ ≠ 0) : Z w S ≠ 0 := by
  have b := (h.control f k).2 ∅ (empty_subset S)
  intro g
  simp only [Z_empty,g,norm_zero,smul_zero] at b
  exact (norm_pos_iff.mpr e).not_ge b


end Gibbs.Dilute
