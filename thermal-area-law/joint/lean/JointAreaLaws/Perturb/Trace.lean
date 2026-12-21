import JointAreaLaws.Perturb.Stability

/-! Stability of the two scalar quantities and their identities with the trace of inserted quarter powers in the physical input convention. -/
noncomputable section
namespace JointAreaLaws.Perturb
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Rates
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {s r t u δ : ℝ} {E F : Energy X} {V W V' W' R S R' S' : Op X}

def step (s : ℝ) := atTime (1/4) s
@[simp] theorem step_re (s : ℝ) : (step s).re = 1/4 := atTime_re _ _

structure Change (V W : Op X) (δ : ℝ) : Prop where
  old : ‖V‖ ≤ 1
  new : ‖W‖ ≤ 1
  distance : ‖W-V‖ ≤ δ

theorem Change.id (h : 0 ≤ δ) : Change (1:Op X) 1 δ :=
  ⟨norm_one.le,norm_one.le,by simpa using h⟩

omit [Nonempty X] in
theorem Change.mul (h : Change V W δ) (hx : matHsNorm R ≤ 1) :
    matHsNorm ((W-V)*R) ≤ δ :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h.distance)

theorem Small.front (h : Small E F s r δ) (hv : Change V V' δ) (hw : Change W W' δ) :
    matHsNorm (side F (step r) V' W'-side E (step s) V W) ≤ 8*δ := by
  let A := exactWord F (step r) W'
  let B := exactWord E (step s) W
  have he : matHsNorm (A-B) ≤ 7*δ := h.word hw.old hw.distance
  change matHsNorm (V'*A-V*B) ≤ _
  rw [show V'*A-V*B = V'*(A-B)+(V'-V)*B by rw [Matrix.mul_sub,Matrix.sub_mul];abel]
  exact (hs_triangle _ _).trans ((add_le_add ((hs_left _ _ hv.new).trans he)
    (hv.mul (word_bound E (step_re _) hw.old))).trans_eq (by ring))

theorem Small.pair (h : Small E F s r δ) (g : Small E F t u δ)
    (hv : Change V V' δ) (hw : Change W W' δ) (hr : Change R R' δ) (hs : Change S S' δ) :
    ‖target F (step r) (step u) V' W' R' S'-target E (step s) (step t) V W R S‖ ≤ 16*δ := by
  let A := side F (step r) V' W'
  let B := side F (step u) R' S'
  let U := side E (step s) V W
  let D := side E (step t) R S
  change ‖trace (A*B)-trace (U*D)‖ ≤ _
  rw [← trace_sub,show A*B-U*D = (A-U)*B+U*(B-D) by
    rw [Matrix.sub_mul,Matrix.mul_sub];abel,trace_add]
  have hp : matHsNorm B ≤ 1 := side_norm F (step_re _) hr.new hs.new
  have hq : matHsNorm U ≤ 1 := side_norm E (step_re _) hv.old hw.old
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_trace_mul_le_hsNorm _ _).trans ((mul_le_of_le_one_right (matHsNorm_nonneg _) hp).trans
      (h.front hv hw))) ((norm_trace_mul_le_hsNorm _ _).trans
      ((mul_le_of_le_one_left (matHsNorm_nonneg _) hq).trans (g.front hr hs)))).trans_eq (by ring))

variable {d b : ℕ} {β : ℝ} {Λ : Box 1 d} (H : Λ.Local b β)

theorem word (s : ℝ) (V : Op Λ.Config) :
    exactWord H.E (step s) V = H.probeWord s V := by
  rw [exactWord,cp_star,H.split_probe]
  have h : star (step s) = s*Complex.I+1/4 := by
    unfold step atTime
    simp;ring
  have hh : step s = 1/4-s*Complex.I := by unfold step atTime;push_cast;rfl
  rw [h,hh]

theorem static (V : Op Λ.Config) : exactWord H.E (step 0) V = H.staticWord V := by
  rw [word];simp [Box.Local.probeWord,Box.Local.evolve,Box.Local.staticWord]

theorem otoc (s : ℝ) (V W : Op Λ.Config) :
    target H.E (step s) (step s) V W V W = H.otoc s V W := by
  rw [target,side,word,H.otoc_trace,sq]

theorem twoPoint (s : ℝ) (V W : Op Λ.Config) :
    target H.E (step 0) (step s) 1 V 1 W = H.twoPoint s V W := by
  rw [target,side,side,static,word,one_mul,one_mul,H.twoPoint_trace]


end JointAreaLaws.Perturb
