import JointAreaLaws.Merge.Route

/-! Two calibrated subintervals provide an initial state for a call on their concatenation. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates Engine Walk Code Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X Y : I → Type} {C : Context I} {L : ℕ} {S : Board C L A X B}
    {i : I} {m n : ℕ} {W : S.Requests}

def final (hm : 0 < m) : Fin m := ⟨m-1,by omega⟩

theorem is_last (hm : 0 < m) : ending (final hm) = true := by
  unfold ending final;apply decide_eq_true;dsimp;omega

theorem left_end (hn : 0 < n) (j : Fin m) : ending (Fin.castAdd n j) = false := by
  unfold ending;apply decide_eq_false;dsimp;omega

theorem right_end (m : ℕ) (j : Fin n) : ending (Fin.natAdd m j) = ending j := by
  apply Bool.eq_iff_iff.mpr;simp [ending,Nat.add_assoc]

theorem left_next (hn : 0 < n) (j : Fin m) (hj : (finRotate m j).val = j.val+1) :
    finRotate (m+n) (Fin.castAdd n j) = Fin.castAdd n (finRotate m j) := by
  apply Fin.ext
  rw [next_val _ (by simp [left_end hn])]
  simp [hj]

theorem right_next (m : ℕ) (j : Fin n) (hj : (finRotate n j).val = j.val+1) :
    finRotate (m+n) (Fin.natAdd m j) = Fin.natAdd m (finRotate n j) := by
  have hm : ending j ≠ true := by
    intro h;have ha := (finRotate n j).isLt;unfold ending at h
    have := of_decide_eq_true h;omega
  apply Fin.ext
  rw [next_val _ (by rw [right_end];exact hm)]
  simp [hj,Nat.add_assoc]

namespace Route
variable (D : Route S Y) (x : Fin m → Y i) (y : Fin n → Y i)

theorem joined (hm : 0 < m) (hn : 0 < n) :
    Joined finSumFinEquiv (D.system i (Fin.append x y)) (D.system i x) (D.system i y)
      (final hm) := by
  constructor
  · intro j;rw [D.site,D.site,finSumFinEquiv_apply_left,Fin.append_left]
  · intro j;rw [D.site,D.site,finSumFinEquiv_apply_right,Fin.append_right]
  · exact D.end_inter _ _ (is_last _)
  · intro j hj
    have he : ending j = false := by
      unfold ending
      exact decide_eq_false fun h => hj (Fin.ext (by dsimp [final];omega))
    rw [D.bond,D.bond,finSumFinEquiv_apply_left,Fin.append_left,left_end hn,he]
  · intro j;rw [D.bond,D.bond,finSumFinEquiv_apply_right,Fin.append_right,right_end]
  · intro j hj;exact left_next hn j (D.advance x j hj)
  intro j hj;exact right_next m j (D.advance y j hj)

theorem restrictionL (v : S.State i m) (w : S.State i n) (j : Fin m) :
    S.fields (Fin.append v w) (finSumFinEquiv (.inl j)) = S.fields v j := by
  rw [finSumFinEquiv_apply_left,Board.fields,Fin.append_left];rfl

theorem restrictionR (v : S.State i m) (w : S.State i n) (j : Fin n) :
    S.fields (Fin.append v w) (finSumFinEquiv (.inr j)) = S.fields w j := by
  rw [finSumFinEquiv_apply_right,Board.fields,Fin.append_right];rfl

theorem good {v : S.State i m} {w : S.State i n} (hv : S.good v) (hw : S.good w) :
    S.good (Fin.append v w) := by
  intro j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j => rw [finSumFinEquiv_apply_left,Fin.append_left];exact hv _
  | inr j => rw [finSumFinEquiv_apply_right,Fin.append_right];exact hw _

theorem combine (h : S.Reader W) {v : S.State i m} {w : S.State i n}
    {hm : 0 < m} {hn : 0 < n} {hl : (m:ℝ) ≤ exp (S.a i).prec} {hr : (n:ℝ) ≤ exp (S.a i).prec}
    (ht : ((m+n:ℕ):ℝ) ≤ exp (S.a i).prec)
    (hv : (D.interval i x hm hl).calibrated v) (hw : (D.interval i y hn hr).calibrated w) :
    let R := D.interval i (Fin.append x y) (by omega) ht
    R.calibrated (R.optimize h (Fin.append v w)) := by
  intro R
  have he := D.joined x y hm hn
  apply R.optimize_good _ (good hv.1 hw.1)
  have hx := energy_base (D.interval i x hm hl) hv
  have hy := energy_base (D.interval i y hn hr) hw
  have hb := (D.grouped i (Fin.append x y)).edges.bound (finSumFinEquiv (.inl (final hm)))
  have hu := he.mass (w := (S.a i).weight) (restrictionL v w) (restrictionR v w)
    (Board.fields_h (Fin.append v w)) (Board.fields_h v) (Board.fields_h w) hb hx hy
  exact hu

end Route


end JointAreaLaws.Merge
