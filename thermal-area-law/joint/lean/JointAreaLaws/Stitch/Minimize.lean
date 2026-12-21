import JointAreaLaws.Stitch.Potential

/-! An exact minimizer of the two pressures. Quadratic control of relative entropy forces equality of the two thermal overlap states. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq T] [Nonempty A] [Nonempty T] [Nonempty B]

variable {L : Op (A × T)} {R : Op (B × T)} {U : Op T}

theorem loss_cont (hl : L.IsHermitian) (hr : R.IsHermitian) (hu : U.IsHermitian) :
    ContinuousAt (loss L R) U := by
  have hf (Y : Type) [Fintype Y] [DecidableEq Y] :
      Continuous (Cells.rightOp Y T) :=
    (Cells.rightOp _ _).toLinearMap.continuous_of_finiteDimensional
  exact ((pressure_cont (couple_h hl hu)).comp (f := couple L)
    (continuousAt_const.add (hf A).continuousAt)).add
    ((pressure_cont (couple_h hr hu.neg)).comp (f := fun V => couple R (-V))
      (continuousAt_const.add ((hf B).comp continuous_neg).continuousAt))

theorem minimize (hl : L.IsHermitian) (hr : R.IsHermitian) (D : Energy A) (G : Energy B) :
    ∃ U : Op T,U.IsHermitian ∧ ‖U‖ ≤ radius L R D G ∧
      ∀ V : Op T,V.IsHermitian → loss L R U ≤ loss L R V := by
  let S := Metric.closedBall (0:Op T) (radius L R D G) ∩ {M | M.IsHermitian}
  have he : IsClosed {M : Op T | M.IsHermitian} :=
    isClosed_eq (f := fun M : Op T => Mᴴ) (g := id)
      continuous_id.matrix_conjTranspose continuous_id
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right he
  have h₀ : (0:Op T) ∈ S := by
    have hp : 0 ≤ log (Fintype.card T) := log_nonneg (by exact_mod_cast Fintype.card_pos (α := T))
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_self];unfold radius;positivity),isHermitian_zero⟩
  obtain ⟨U,hu,hmin⟩ := hc.exists_isMinOn ⟨0,h₀⟩
    (show ContinuousOn (loss L R) S from fun _ h => (loss_cont hl hr h.2).continuousWithinAt)
  refine ⟨U,hu.2,by simpa using Metric.mem_closedBall.mp hu.1,?_⟩
  intro V hv
  rcases le_total (loss L R 0) (loss L R V) with h|h
  · exact (hmin h₀).trans h
  obtain ⟨F,hF,hr',hf⟩ := compactify hl hr D G hv h
  exact (hmin (show F ∈ S from ⟨Metric.mem_closedBall.mpr (by simpa using hr'),hF⟩)).trans_eq hf

theorem variation (E : Energy T) {N : Op T} (hN : N.IsHermitian) :
    pressure N ≤ log E.Z - (E.gibbs.mean (N-E.mat)).re + ‖N-E.mat‖^2 := by
  let F := Energy.ofHermitian _ hN
  have hh := E.entropy_stability F
  have he := F.gibbs.entropy_nonneg _ E.faithful
  rw [E.entropy_gibbs F,show F.mat = N from Energy.ofHermitian_mat _ _,as_energy] at hh
  linarith

theorem side_step (E : Energy (A × T)) (he : E.mat = L) {V : Op T} (hv : V.IsHermitian) (s : ℝ) :
    pressure (couple L ((s:ℂ) • V)) ≤ pressure L - s*((right E.gibbs).mean V).re + s^2*‖V‖^2 := by
  have hl : L.IsHermitian := he ▸ E.hermitian
  have ht := variation E (couple_h hl (hv.smul (show IsSelfAdjoint (s:ℂ) by simp [IsSelfAdjoint])))
  rw [← logZ,he,couple,add_sub_cancel_left,map_smul,State.mean_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Cells.right_eq,← right_mean] at ht
  rw [couple,map_smul,Cells.right_eq]
  apply ht.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (show ‖(1:Op A) ⊗ₖ V‖ ≤ ‖V‖ by rw [← Cells.right_eq];exact embed_norm _ _)
    2) (sq_nonneg _))

theorem quadratic {a b : ℝ} (hb : 0 < b) (h : ∀ x : ℝ,x*a ≤ x^2*b) : a ≤ 0 := by
  by_contra! ha
  have he := h (a/(2*b))
  field_simp at he
  nlinarith

theorem matching (hu : U.IsHermitian)
    (h : ∀ V : Op T,V.IsHermitian → loss L R U ≤ loss L R V)
    (E : Energy (A × T)) (F : Energy (B × T)) (he : E.mat = couple L U) (hf : F.mat = couple R (-U)) :
    (right E.gibbs).mat = (right F.gibbs).mat := by
  let X := right E.gibbs
  let Y := right F.gibbs
  let V := X.mat - Y.mat
  have hv : V.IsHermitian := X.psd.1.sub Y.psd.1
  have hm : (X.mean V).re - (Y.mean V).re = matHsNorm V ^ 2 := by
    rw [matHsNorm_sq,matHsNormSq,matInner,hv.eq]
    change _ = ((X.mat-Y.mat)*V).trace.re
    rw [Matrix.sub_mul,trace_sub,Complex.sub_re,State.mean,State.mean]
  have hg : (X.mean V).re - (Y.mean V).re ≤ 0 := by
    apply quadratic (b := 2*‖V‖^2+1) (by positivity)
    intro s
    have h₁ := side_step E he hv s
    have h₂ := side_step F hf hv (-s)
    have h₃ := h (U+(s:ℂ) • V) (hu.add (hv.smul (by simp [IsSelfAdjoint])))
    unfold loss at h₃
    have ea : couple L (U + (s:ℂ) • V) = couple (couple L U) ((s:ℂ) • V) := by
      rw [couple,couple,couple,map_add,add_assoc]
    have eb : couple R (-(U + (s:ℂ) • V)) = couple (couple R (-U)) ((↑(-s:ℝ):ℂ) • V) := by
      rw [couple,couple,couple,Complex.ofReal_neg,neg_smul,neg_add,map_add,add_assoc]
    rw [ea,eb] at h₃
    unfold X Y
    linarith [sq_nonneg s]
  rw [hm] at hg
  have hz : matHsNorm V = 0 := by nlinarith
  rw [← schattenNorm_two] at hz
  exact sub_eq_zero.mp ((schattenNorm_eq_zero_iff (by norm_num) _).mp hz)


end JointAreaLaws.Stitch
