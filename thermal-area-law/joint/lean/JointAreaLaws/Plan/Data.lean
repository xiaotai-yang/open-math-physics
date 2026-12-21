import JointAreaLaws.Plan.Rows

/-! Injectivity, separation and nearest-neighbor conditions for the rectangular rows and outgoing leads. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {m n l s : ℕ}

theorem stored_below (hn : n+1 ≤ s) (i : Fin (n+1)) : s-(n+1)+i.val < s := by omega

theorem pos_inj (hn : n+1 ≤ s) : Function.Injective (pos (m := m) (n := n) s) := by
  rintro ⟨⟨r,i|(_|u)⟩,j⟩ ⟨⟨w,k|(_|v)⟩,a⟩ he <;>
    simp only [pos,Prod.mk.injEq] at he
  · obtain ⟨h₁,h₂⟩ := col_inj he.1
    rw [h₁,h₂,Fin.ext (Nat.add_left_cancel he.2)]
  · exact ((stored_below hn i).ne he.2).elim
  · exact (((stored_below hn i).trans (row_gt _ _ _)).ne he.2).elim
  · exact ((stored_below hn k).ne' he.2).elim
  · obtain ⟨rfl,rfl⟩ := col_inj he.1;rfl
  · exact ((row_gt _ _ _).ne he.2).elim
  · exact (((stored_below hn k).trans (row_gt _ _ _)).ne' he.2).elim
  · exact ((row_gt _ _ _).ne' he.2).elim
  obtain ⟨rfl,rfl,rfl⟩ := tree_inj ((row_strict m s).injective he.2) he.1
  rfl

theorem tip_inj (s : ℕ) : Function.Injective (tip (m := m) (l := l) s) := by
  rintro ⟨⟨r,x⟩,i⟩ ⟨⟨w,y⟩,j⟩ h
  simp only [tip,Prod.mk.injEq] at h
  obtain ⟨rfl,hx,_⟩ := tree_inj (u := leaf x) (v := leaf y) rfl h.1
  rw [leaf_inj hx,Fin.ext (Nat.add_left_cancel h.2)]

theorem tip_height (s : ℕ) (a : Port m l) : row m s m < (tip s a).2 := by
  rw [tip];dsimp;omega

theorem pos_tip (hn : n+1 ≤ s) (v : Place m n) (a : Port m l) : pos s v ≠ tip s a :=
  fun he => ((pos_limit hn v).trans_lt (tip_height s a)).ne (congrArg Prod.snd he)

theorem inside_iff (hn : n+1 ≤ s) (hw : N m * (m+1) ≤ s) (v : Place m n) :
    corner s (pos s v) ↔ Device.interior v.1.2 := by
  rcases v with ⟨⟨r,i|(_|u)⟩,j⟩
  · exact iff_true_intro ⟨(col_range r j).le.trans hw,(stored_below hn i).le⟩
  · exact iff_true_intro ⟨(col_range r j).le.trans hw,le_rfl⟩
  exact iff_false_intro fun h => (row_gt _ _ _).not_ge h.2

theorem tip_out (s : ℕ) (a : Port m l) : ¬corner s (tip s a) :=
  fun h => ((row_gt _ _ _).trans (tip_height _ _)).not_ge h.2

theorem pos_step (s : ℕ) (v : Slot (Copies m) m n) (j : Fin m) :
    dist (pos s (v,j.castSucc)) (pos s (v,j.succ)) ≤ 1 := by
  rcases v with ⟨r,i|(_|u)⟩ <;>
    simp only [pos,treeCol,col,Fin.val_succ,Fin.val_castSucc,dist,Nat.dist] <;> omega

theorem pos_next (hn : n+1 ≤ s) (e : Joint (Copies m) m n) (h : splitEdge e.2 = false) (j) :
    dist (pos s (up e,j)) (pos s (down e,j)) ≤ 1 := by
  rcases e with ⟨r,i|(_|(_|u))⟩ <;> try contradiction
  all_goals simp only [pos,up,down,src,dst,storage,port,external,tree_root,depth_root,row_zero,
    Fin.val_succ,Fin.val_castSucc,Fin.val_last,dist,Nat.dist];omega

theorem tip_step (s : ℕ) (a : Address (Copies m) m) (j : Fin l) :
    dist (tip s (a,j.castSucc)) (tip s (a,j.succ)) ≤ 1 := by
  simp only [tip,Fin.val_succ,Fin.val_castSucc,dist,Nat.dist];omega

theorem tip_contact (s : ℕ) (a : Address (Copies m) m) :
    dist (pos s (startAt n a)) (tip (l := l) s (a,0)) ≤ 1 := by
  simp only [tip,pos,startAt,leafAt,external,depth_leaf,Fin.val_zero,dist,Nat.dist];omega


end JointAreaLaws.Plan
