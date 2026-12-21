import JointAreaLaws.Conditioning.Sum

/-! Separating a single group and its field query. The local matrix inserted at that location is the only part which changes. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (H : Line I X Y Z) (P : I → Field.Pair Y Z) {i : I} {F : Finset I} {w : ℝ}

def insertAt (H : Line I X Y Z) (P : I → Field.Pair Y Z) (i : I) (F : Finset I)
    (K : Op (X × Y × Z)) :=
  Step.bonds X H.p H.edge + ∑ j, oneFactor j (Function.update (H.keep true P F) i K j)

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem keep_at (hi : i ∉ F) : H.matrix true P F = insertAt H P i F (H.site i) := by
  unfold Line.matrix insertAt
  have he : Function.update (H.keep true P F) i (H.site i) = H.keep true P F :=
    (show H.keep true P F i = H.site i from if_neg hi) ▸ Function.update_eq_self i (H.keep true P F)
  rw [he]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem remove_at (i : I) (F : Finset I) (U : Field.Pair Y Z) :
    H.matrix true (Function.update P i U) (insert i F) =
      insertAt H P i F (U.deleted true (H.site i)) := by
  unfold Line.matrix insertAt
  congr 1;refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j;simp [Line.keep]
  simp [Line.keep,hj]

theorem insert_sum (i : I) (f : Finset I → ℝ) :
    ∑ F ∈ Flags.marked i,f F = ∑ F ∈ (Flags.marked i)ᶜ,f (insert i F) := by
  refine sum_bij' (fun F _ => F.erase i) (fun F _ => insert i F)
    (by simp [Flags.marked]) (by simp [Flags.marked]) ?_ ?_ ?_
  · intro F hF;exact insert_erase (mem_filter.mp hF).2
  · intro F hF;exact erase_insert (by simpa [Flags.marked] using hF)
  intro F hF;rw [insert_erase (mem_filter.mp hF).2]

def toll (w : ℝ) (F : Finset I) : ℝ := 2*F.card*log w

omit [Fintype I] [DecidableEq I] in
theorem toll_exp (hw : 0 < w) (F : Finset I) : exp (toll w F) = (w^F.card)^2 := by
  rw [toll,show 2*(F.card:ℝ)*log w = 2*(F.card*log w) by ring,two_mul,
    exp_add,exp_nat_mul,exp_log hw,sq]

theorem shifted_weight {P : I → Field.Pair Y Z} (hp : Legal P) (hw : 0 < w)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (e : T ≃ (I → X × Y × Z)) (F : Finset I) :
    weight H w P F = exp (pressure (renameOp e (H.matrix true P F) -
      (toll w F:ℂ) • (1:Op T))) := by
  rw [shift (embed_hermitian _ (H.matrix_h true hp F)),pressure_rename (H.matrix_h true hp F),
    exp_add,toll_exp hw,weight,mul_comm]

theorem removed_weight {P : I → Field.Pair Y Z} (hp : Legal P) (hw : 0 < w)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] (e : T ≃ (I → X × Y × Z)) (hi : i ∉ F)
    {U : Field.Pair Y Z} (hu : U.herm) :
    weight H w (Function.update P i U) (insert i F) =
      w^2 * exp (pressure (renameOp e (insertAt H P i F (U.deleted true (H.site i))) -
        (toll w F:ℂ) • (1:Op T))) := by
  rw [← remove_at]
  have hm := H.matrix_h true (update_legal hp hu i) (insert i F)
  rw [shift (embed_hermitian _ hm),pressure_rename hm,exp_add,toll_exp hw,
    weight,card_insert_of_notMem hi,pow_succ];ring


end JointAreaLaws.Conditioning
