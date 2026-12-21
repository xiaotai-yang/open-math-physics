import JointAreaLaws.Stitch.Minimize

/-! Partition comparison with a single bounded boundary potential. The potential may depend on both exteriors but its norm bound is local. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y T : Type} {k u : ℕ} {W : Fin k → Type}
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)] {b : ℝ}

theorem value_eq {L : Op (A × T)} {R : Op (B × T)} {M U : Op T}
    (D : Energy (A × T)) (G : Energy (B × T))
    (hd : D.mat = couple L U) (hg : G.mat = couple (couple R M) (-U))
    (he : (right D.gibbs).mat = (right G.gibbs).mat) :
    loss L (couple R M) U = S D.gibbs + S G.gibbs -
      ((D.gibbs.mean L).re + (G.gibbs.mean R).re + ((right D.gibbs).mean M).re) := by
  have ht (V : Op T) : (G.gibbs.mean (Cells.rightOp B T V)).re = ((right D.gibbs).mean V).re := by
    rw [Cells.right_eq,← right_mean,State.mean,State.mean,he]
  have hl (V : Op T) : (D.gibbs.mean (Cells.rightOp A T V)).re = ((right D.gibbs).mean V).re := by
    rw [Cells.right_eq,← right_mean]
  rw [loss,← hd,← hg,logZ,logZ]
  have hd' := Decode.gibbs_free D
  have hg' := Decode.gibbs_free G
  rw [hd,couple,State.mean_add,Complex.add_re,hl] at hd'
  rw [hg,couple,couple,State.mean_add,State.mean_add,Complex.add_re,Complex.add_re,ht,ht,
    State.mean_neg,Complex.neg_re] at hg'
  linarith

omit [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Y] [∀ (i : Fin k), Nonempty (W i)] in
theorem whole_h {L : Op (A × X)} {R : Op (B × Y)} {M : Op (Space X Y W)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian) :
    (whole L R M).IsHermitian :=
  ((embed_hermitian _ (embed_hermitian _ hl)).add
    (embed_hermitian _ (embed_hermitian _ hr))).add (embed_hermitian _ hm)

theorem split {L : Op (A × X)} {R : Op (B × Y)} {M : Op (Space X Y W)}
    (hl : L.IsHermitian) (hr : R.IsHermitian) (hm : M.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : k = 8*(2*u))
    (E : Energy A) (F : Energy B) :
    let P := extend A (fstView X Y W) L
    let Q := couple (extend B (sndView X Y W) R) M
    ∃ U : Op (Space X Y W),U.IsHermitian ∧ ‖U‖ ≤ radius P Q E F ∧
      loss P Q U ≤ pressure (whole L R M) + allowance (Space X Y W) b u := by
  intro P Q
  have hp : P.IsHermitian := embed_hermitian _ hl
  have hq : Q.IsHermitian := couple_h (embed_hermitian _ hr) hm
  obtain ⟨U,hU,huB,hmin⟩ := minimize hp hq E F
  let D := Energy.ofHermitian _ (couple_h hp hU)
  let G := Energy.ofHermitian _ (couple_h hq hU.neg)
  let H := Energy.ofHermitian _ (whole_h hl hr hm)
  have hd : D.mat = couple P U := Energy.ofHermitian_mat _ _
  have hg : G.mat = couple Q (-U) := Energy.ofHermitian_mat _ _
  have he := matching hU hmin D G hd hg
  have ht := Plane.faithful_right D.faithful
  refine ⟨U,hU,huB,?_⟩
  have hj := join hl hr hm hs hc hu hk H (Energy.ofHermitian_mat _ _) D.gibbs G.gibbs _
    ht rfl he.symm
  rw [show log H.Z = pressure (whole L R M) from as_energy _] at hj
  exact le_trans (value_eq D G hd hg he).le hj


end JointAreaLaws.Stitch
