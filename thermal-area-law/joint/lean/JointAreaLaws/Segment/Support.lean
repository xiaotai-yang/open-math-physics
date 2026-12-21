import JointAreaLaws.Segment.Bonds

/-! A nearest-neighbor line has at most two incident couplings at a specified group. The arbitrary exterior terms are retained without charging their norms. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Cells Stitch
variable {I X Y Z A B C D : Type} [LinearOrder I] [Fintype I]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype D] [DecidableEq D] [Nonempty D]
    {H : Line I X Y Z} {e : Y ≃ A × B} {f : Z ≃ C × D} {b : ℝ}

structure Edges (H : Line I X Y Z) (e : Y ≃ A × B) (f : Z ≃ C × D) (b : ℝ) : Prop where
  bound : ∀ j,‖H.edge j‖ ≤ b
  advance : ∀ j,H.edge j ≠ 0 → j < H.p j
  next : ∀ j,H.edge j ≠ 0 → ∀ i,j < i → H.p j ≤ i
  left : ∀ j,Inside (extend Z e) (H.edge j)
  right : ∀ j,Inside ((renameOp (prodComm Z Y)).comp (extend Y f)) (H.edge j)

variable (i : I)

theorem farL_exact : Exact (wp (X := X) (Y := Y) (Z := Z) i) :=
  ll_exact.comp (left_exact _ _)
theorem farR_exact : Exact (ep (X := X) (Y := Y) (Z := Z) i) :=
  rr_exact.comp (left_exact _ _)
theorem edgeL_exact (e : Y ≃ A × B) : Exact (edgeL (X := X) (Z := Z) i e) :=
  ll_exact.comp (Exact.on _)
theorem edgeR_exact (f : Z ≃ C × D) : Exact (edgeR (X := X) (Y := Y) i f) :=
  rr_exact.comp (Exact.on _)

theorem Edges.each (h : Edges H e f b) (j : I) :
    ∃ (P : Op (West i X Y Z)) (Q : Op (East i X Y Z))
      (U : Op (West i X Y Z × A)) (V : Op (East i X Y Z × C)),
      P.IsHermitian ∧ Q.IsHermitian ∧ U.IsHermitian ∧ V.IsHermitian ∧
      ‖U‖ ≤ (if H.p j = i then b else 0) ∧ ‖V‖ ≤ (if j=i then b else 0) ∧
      action i H j (H.edge j) = wp i P + ep i Q + edgeL i e U + edgeR i f V := by
  have hu := (norm_nonneg _).trans (h.bound j)
  have hl : 0 ≤ if H.p j = i then b else 0 := by split <;> linarith
  have hr : 0 ≤ if j = i then b else 0 := by split <;> linarith
  have hh := embed_hermitian (action i H j) (H.adj j)
  have hb := (embed_norm (action i H j) (H.edge j)).trans (h.bound _)
  by_cases hz : H.edge j = 0
  · exact ⟨0,0,0,0,isHermitian_zero,isHermitian_zero,isHermitian_zero,isHermitian_zero,
      by rw [norm_zero];exact hl,by rw [norm_zero];exact hr,by simp [hz]⟩
  have ha := h.advance j hz
  rcases lt_trichotomy j i with hj|rfl|hj
  · rcases (h.next _ hz _ hj).eq_or_lt with ht|ht
    · obtain ⟨M,hM⟩ := h.left j
      have hd := reach_left i H hj ht e M
      rw [hM] at hd
      obtain ⟨U,he⟩ := hd
      have hs := edgeL_exact (X := X) (Z := Z) i e
      refine ⟨0,0,U,0,isHermitian_zero,isHermitian_zero,hs.herm (by rwa [he]),
        isHermitian_zero,?_,by rwa [norm_zero],by simp [he]⟩
      rw [if_pos ht,← hs U,he];exact hb
    obtain ⟨P,hP⟩ := earlier i H hj ht
    have hs := farL_exact (X := X) (Y := Y) (Z := Z) i
    exact ⟨P,0,0,0,hs.herm (by rwa [hP]),isHermitian_zero,isHermitian_zero,isHermitian_zero,
      by rw [norm_zero];exact hl,by rw [norm_zero];exact hr,by simp [hP]⟩
  · obtain ⟨M,hM⟩ := h.right j
    change renameOp _ (extend Y f M) = _ at hM
    have hd := reach_right j H ha f M
    rw [hM] at hd
    obtain ⟨V,he⟩ := hd
    have hs := edgeR_exact (X := X) (Y := Y) j f
    refine ⟨0,0,0,V,isHermitian_zero,isHermitian_zero,isHermitian_zero,hs.herm (by rwa [he]),
      by rw [norm_zero];exact hl,?_,by simp [he]⟩
    rw [if_pos rfl,← hs V,he];exact hb
  obtain ⟨Q,hQ⟩ := later i H hj (lt_trans hj ha)
  have hs := farR_exact (X := X) (Y := Y) (Z := Z) i
  exact ⟨0,Q,0,0,isHermitian_zero,hs.herm (by rwa [hQ]),isHermitian_zero,isHermitian_zero,
    by rw [norm_zero];exact hl,by rw [norm_zero];exact hr,by simp [hQ]⟩


end JointAreaLaws.Segment
