import JointAreaLaws.Interlace.Coordinates

/-! Interleave the storage columns and stretch the space between successive tree rows. Horizontal nearest-neighbor edges inside each register remain at distance one, as do the leads. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
namespace Color
variable (C : Color m D)

def data (s : ℕ) (x : Place m n) := C.map s (Plan.pos s x)
def output (s : ℕ) (a : Port m l) :=
  (C.column (tip s a).1,line D m s m + 1 + a.2.val)

theorem data_inj (hn : n+1 ≤ s) : Function.Injective (C.data (n := n) s) :=
  (C.map_inj _).comp (pos_inj hn)

theorem output_inj (s : ℕ) : Function.Injective (C.output (l := l) s) := by
  intro x y he
  have h₁ := C.column_inj (Prod.mk.inj he).1
  have h₂ : x.2.val = y.2.val := Nat.add_left_cancel (Prod.mk.inj he).2
  exact tip_inj s (Prod.ext h₁ (congrArg (row m s m+1+·) h₂))

theorem data_top (hn : n+1 ≤ s) (x : Place m n) :
    (C.data s x).2 ≤ line D m s m := (strict C.pos s).monotone (pos_limit hn x)

theorem apart (hn : n+1 ≤ s) (x : Place m n) (a : Port m l) : C.data s x ≠ C.output s a := by
  intro h
  have he := C.data_top hn x
  rw [h] at he;change line D m s m + 1 + a.2.val ≤ _ at he;omega

theorem inside (hn : n+1 ≤ s) (hw : N m*D*D ≤ s) (x : Place m n) :
    corner s (C.data s x) ↔ Device.interior x.1.2 := by
  rcases x with ⟨⟨r,i|(_|u)⟩,j⟩
  · apply iff_true_intro
    exact ⟨(C.store _ _).le.trans hw,by
      change spread D s (s-(n+1)+i.val) ≤ s
      rw [spread,if_pos (stored_below hn i).le];exact (stored_below hn i).le⟩
  · exact iff_true_intro ⟨(C.store _ _).le.trans hw,(base ..).le⟩
  exact iff_false_intro fun h => (line_gt D m s (depth u)).not_ge h.2

theorem horizontal (s : ℕ) (v : Slot (Copies m) m n) (j : Fin m) :
    Plan.dist (C.data s (v,j.castSucc)) (C.data s (v,j.succ)) ≤ 1 := by
  rcases v with ⟨r,i|(_|u)⟩ <;>
    simp only [data,map,Plan.pos,treeCol,col,Plan.dist,Nat.dist,C.column_at j.castSucc.isLt,
      C.column_at j.succ.isLt] <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

theorem vertical (hn : n+1 ≤ s) (e : Joint (Copies m) m n)
    (h : splitEdge e.2 = false) (j) :
    Plan.dist (C.data s (up e,j)) (C.data s (down e,j)) ≤ 1 := by
  rcases e with ⟨r,i|(_|(_|u))⟩ <;> try contradiction
  all_goals simp only [data,map,Plan.pos,up,down,src,dst,storage,port,external,tree_root,
    depth_root,row_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,Plan.dist,Nat.dist,
    root,base]
  all_goals first | omega | (unfold spread;split_ifs <;> omega)

theorem step (s : ℕ) (a : Address (Copies m) m) (j : Fin l) :
    Plan.dist (C.output s (a,j.castSucc)) (C.output s (a,j.succ)) ≤ 1 := by
  simp only [output,Plan.tip,Fin.val_succ,Fin.val_castSucc,Plan.dist,Nat.dist];omega

theorem contact (s : ℕ) (a : Address (Copies m) m) :
    Plan.dist (C.data s (startAt n a)) (C.output (l := l) s (a,0)) ≤ 1 := by
  simp only [output,data,map,Plan.tip,Plan.pos,startAt,leafAt,external,depth_leaf,Fin.val_zero,
    Plan.dist,Nat.dist,line];omega

end Color


end JointAreaLaws.Interlace
