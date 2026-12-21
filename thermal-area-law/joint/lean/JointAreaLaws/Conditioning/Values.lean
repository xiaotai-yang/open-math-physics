import JointAreaLaws.Field.Rough

/-! Unnormalized weights and conditional queries, with the penalty and unused-core factors separated from the value optimized by the coordinate search. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch
variable {I X Y Z A : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {P : I → Field.Pair Y Z} {b w : ℝ} {i : I}

def weight (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z) (F : Finset I) :=
  (w^F.card)^2 * exp (pressure (H.matrix true P F))

def yes (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z) (i : I) :=
  ∑ F ∈ (Flags.marked i)ᶜ,weight H w P F

def no (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z) (i : I) :=
  ∑ F ∈ Flags.marked i,weight H w P F

def tax (X : Type) [Fintype X] (w : ℝ) := w^2 * Fintype.card X

variable {H : Line I X Y Z}

theorem weight_eq (H : Line I X Y Z) (w : ℝ) (hp : Legal P) :
    weight H w P = Flags.weights w (H.energy true hp) := by
  funext F
  rw [weight,← H.energy_mat true hp F,logZ,exp_log (Energy.Z_pos _)]
  rfl

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem weight_nn (H : Line I X Y Z) (P : I → Field.Pair Y Z) (w : ℝ) (F : Finset I) :
    0 ≤ weight H w P F := mul_nonneg (sq_nonneg _) (exp_pos _).le

theorem marked_up (i : I) : Process.Upward (Flags.marked i) :=
  fun _ h _ => mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_filter.mp h).2⟩

theorem marked_nonempty (i : I) : (Flags.marked i).Nonempty :=
  ⟨{i},by simp [Flags.marked]⟩

theorem tax_pos (X : Type) [Fintype X] [Nonempty X] (hw : 0 < w) : 0 < tax X w :=
  mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)

omit [Fintype I] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem update_legal (hp : Legal P) {U : Field.Pair Y Z} (hu : U.herm) (i : I) :
    Legal (Function.update P i U) := by
  intro j;by_cases he : j = i
  · subst j;simpa
  rw [Function.update_of_ne he];exact hp _

omit [Fintype I] [Nonempty Y] [Nonempty Z] in
theorem update_bounded (hp : Field.Bounded P b) {U : Field.Pair Y Z} (hu : U.small b) (i : I) :
    Field.Bounded (Function.update P i U) b := by
  intro j;by_cases he : j = i
  · subst j;simpa
  rw [Function.update_of_ne he];exact hp _

structure View (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z)
    (i : I) (O : Op (A × Y × Z)) : Prop where
  keep : yes H w P i = exp (pressure (shared O (H.site i)))
  remove : ∀ U : Field.Pair Y Z,U.herm →
    no H w (Function.update P i U) i = tax X w * exp (loss O (H.site i) U.sum)

variable {O : Op (A × Y × Z)}

omit [Nonempty Y] [Nonempty Z] [Nonempty A] in
theorem View.log (h : View H w P i O) (hw : 0 < w) {U : Field.Pair Y Z} (hu : U.herm) :
    Real.log (no H w (Function.update P i U) i) - Real.log (tax X w) = loss O (H.site i) U.sum := by
  rw [h.remove U hu,log_mul (tax_pos X hw).ne' (exp_pos _).ne',log_exp,add_sub_cancel_left]

omit [Nonempty A] [Nonempty Y] [Nonempty Z] in
theorem View.reset (h : View H w P i O) (hw : 0 < w) {U : Field.Pair Y Z} (hu : U.herm)
    {g p : ℝ} (hg : loss O (H.site i) U.sum ≤ pressure (shared O (H.site i))+g)
    (ht : tax X w*exp g ≤ p) :
    Flags.Reset i (weight H w P) (weight H w (Function.update P i U)) p := by
  refine ⟨?_,weight_nn _ _ _,weight_nn _ _ _,?_⟩
  · intro F hF
    rw [weight,H.unchanged true P hF];rfl
  change no H w (Function.update P i U) i ≤ p * yes H w P i
  rw [h.remove U hu,h.keep]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg) (tax_pos X hw).le)
  rw [exp_add,mul_comm (exp _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le


end JointAreaLaws.Conditioning
