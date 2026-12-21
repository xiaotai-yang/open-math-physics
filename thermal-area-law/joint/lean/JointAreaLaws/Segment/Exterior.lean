import JointAreaLaws.Segment.Support

/-! The exterior Hamiltonians contain all internal bonds and all flags on their respective intervals. Only one endpoint coupling is charged on either side. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Cells Stitch Conditioning
variable {I X Y Z A B C D J : Type} [LinearOrder I] [Fintype I]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype J] [DecidableEq J]
    {H : Line I X Y Z} {e : Y ≃ A × B} {f : Z ≃ C × D} {b : ℝ}

variable (i : I)

theorem Edges.total (h : Edges H e f b) :
    ∃ (P : Op (West i X Y Z)) (Q : Op (East i X Y Z))
      (U : Op (West i X Y Z × A)) (V : Op (East i X Y Z × C)),
      P.IsHermitian ∧ Q.IsHermitian ∧ U.IsHermitian ∧ V.IsHermitian ∧ ‖U‖ ≤ b ∧ ‖V‖ ≤ b ∧
      cut i X Y Z (bonds X H.p H.edge) =
        wp i P + ep i Q + edgeL i e U + edgeR i f V := by
  choose P Q U V hp hq hu hv hl hr he using h.each i
  refine ⟨_,_,_,_,sum_h univ P hp,sum_h univ Q hq,sum_h univ U hu,sum_h univ V hv,?_,?_,?_⟩
  · refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hl j).trans_eq ?_)
    simp only [← H.p.eq_symm_apply,sum_ite_eq',mem_univ,if_true]
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hr j).trans_eq (by simp))
  rw [bonds,map_sum,map_sum]
  simp only [← factor_eq]
  change (∑ j, action i H j (H.edge j)) = _
  simp only [he,map_sum,sum_add_distrib]

variable (H) (P : I → Field.Pair Y Z)

def outer (a : J → I) (F : Finset J) :=
  ∑ j,oneFactor j (if j ∈ F then (P (a j)).deleted true (H.site (a j)) else H.site (a j))

def exterior (a : J → I) (M : Op (J → X × Y × Z)) (w : ℝ) (F : Finset J) :=
  M + outer H P a F - (toll w F:ℂ) • (1:Op (J → X × Y × Z))

variable {P}

omit [LinearOrder I] [Fintype I] [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem exterior_h (hp : Legal P) (a : J → I) {M : Op (J → X × Y × Z)} (hm : M.IsHermitian)
    (w : ℝ) (F : Finset J) : (exterior H P a M w F).IsHermitian := by
  refine (hm.add (sum_h _ _ fun j => ?_)).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  rw [Replica.single_map];apply embed_hermitian
  split
  · exact (hp _).deleted _ _
  exact H.good _

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem sites (P : I → Field.Pair Y Z) (s : Finset (Past i)) (t : Finset (Future i))
    (K : Op (X × Y × Z)) :
    cut i X Y Z (insertAt H P i (flags i (s,t)).val K) =
      cut i X Y Z (bonds X H.p H.edge) +
      (wp i (outer H P (@Subtype.val I (fun j => j < i)) s) +
       ep i (outer H P (@Subtype.val I (fun j => i < j)) t) + CC _ _ _ _ _ K) := by
  rw [insertAt,map_add,map_sum,split_sum i,Function.update_self,cut_here]
  unfold outer
  rw [map_sum,map_sum]
  congr 3
  · refine sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne j.property.ne,Line.keep,cut_past i j]
    simp only [flags_left];rfl
  · refine sum_congr rfl fun j _ => ?_
    rw [Function.update_of_ne j.property.ne',Line.keep,cut_future i j]
    simp only [flags_right];rfl


end JointAreaLaws.Segment
