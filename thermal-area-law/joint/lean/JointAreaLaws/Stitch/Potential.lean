import JointAreaLaws.Stitch.Entropy

/-! The two complementary window potentials minimize a finite log-partition function. Up to opposite scalar shifts, the search can be restricted to a bounded ball. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Filter
open scoped Topology
variable {A B T : Type} [Fintype A] [Fintype B] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq T] [Nonempty A] [Nonempty T] [Nonempty B]

def pressure (M : Op T) := log (Gibbs.partition M).re

omit [Nonempty T] in
theorem logZ (E : Energy T) : pressure E.mat = log E.Z := by
  rw [pressure,E.partition_mat,Complex.ofReal_re]

omit [Nonempty T] in
theorem as_energy {M : Op T} (h : M.IsHermitian) :
    log (Energy.ofHermitian M h).Z = pressure M := by rw [← logZ,Energy.ofHermitian_mat]

theorem pressure_cont {M : Op T} (h : M.IsHermitian) : ContinuousAt pressure M := by
  have he : (Gibbs.partition M).re ≠ 0 := by
    have hi := (Energy.ofHermitian _ h).partition_mat
    rw [Energy.ofHermitian_mat] at hi
    rw [hi,Complex.ofReal_re]
    exact (Energy.ofHermitian _ h).Z_pos.ne'
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op T)
  have hc : Continuous (fun P : Op T => (Gibbs.partition P).re) := by
    apply Complex.continuous_re.comp
    unfold Gibbs.partition
    apply Continuous.matrix_trace
    fun_prop
  exact hc.continuousAt.log he

theorem pressure_lipschitz {M N : Op T} (h : M.IsHermitian) (k : N.IsHermitian) :
    pressure M - pressure N ≤ ‖N-M‖ := by
  have he := (Energy.ofHermitian _ h).pressure_one_side (Energy.ofHermitian _ k)
  rwa [as_energy,as_energy,Energy.ofHermitian_mat,Energy.ofHermitian_mat] at he

theorem shift {M : Op T} (h : M.IsHermitian) (c : ℝ) :
    pressure (M - (c:ℂ) • 1) = pressure M + c := by
  let E := Energy.ofHermitian M h
  have he : (offset E c).mat = M-(c:ℂ) • 1 := by rw [offset_mat,Energy.ofHermitian_mat]
  rw [← he,logZ,offset_Z,log_mul E.Z_pos.ne' (exp_pos _).ne',log_exp,as_energy]

theorem span_bound {M : Op T} (h : M.IsHermitian) :
    ∃ c : ℝ, ‖M-(c:ℂ) • 1‖ ≤ pressure M + pressure (-M) := by
  obtain ⟨E,c,he,h0,hZ⟩ := Replica.bottom M h
  let F : Energy T := ⟨E.U,E.unit,fun i => -E.E i⟩
  have hF : F.mat = -E.mat := by
    rw [Energy.mat,Energy.mat]
    simp only [F,Complex.ofReal_neg]
    rw [← diagonal_neg (fun i => (E.E i:ℂ)),Matrix.mul_neg,Matrix.neg_mul]
  have hf : pressure M + pressure (-M) = log E.Z + log F.Z := by
    rw [← logZ E,← logZ F,hF,he,shift h,show -(M-(c:ℂ) • 1) = -M-((-c:ℝ):ℂ) • 1 by
      rw [Complex.ofReal_neg,neg_smul];abel,shift h.neg];ring
  refine ⟨c,?_⟩
  rw [hf,← he]
  apply le_trans _ (le_add_of_nonneg_left (log_nonneg hZ))
  change opNorm _ ≤ _
  rw [Energy.mat,opNorm_mul_unitary_right (unitaryGroup_conjTranspose E.unit),
    opNorm_mul_unitary_left E.unit,opNorm_diagonal]
  have hh (i) : 0 ≤ E.E i := by
    simpa using energy_lower E 0 (by simpa using h0) i
  have hu (i) : E.E i ≤ log F.Z := by
    have hb := single_le_sum (f := fun j => exp (-F.E j)) (fun _ _ => (exp_pos _).le)
      (mem_univ i)
    change exp (-F.E i) ≤ F.Z at hb
    rw [show F.E i = -E.E i from rfl,neg_neg] at hb
    exact (le_log_iff_exp_le F.Z_pos).mpr hb
  let i : T := Classical.arbitrary T
  refine (pi_norm_le_iff_of_nonneg ((hh i).trans (hu i))).mpr fun j => ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (hh j)]
  exact hu _

def couple (L : Op (A × T)) (U : Op T) := L + Cells.rightOp _ _ U
def loss (L : Op (A × T)) (R : Op (B × T)) (U : Op T) :=
  pressure (couple L U) + pressure (couple R (-U))

omit [Nonempty A] [Nonempty T] in
theorem couple_h {L : Op (A × T)} {U : Op T} (hl : L.IsHermitian) (h : U.IsHermitian) :
    (couple L U).IsHermitian := hl.add (embed_hermitian _ h)

variable {L : Op (A × T)} {R : Op (B × T)}

theorem separated (hl : L.IsHermitian) (D : Energy A) {U : Op T} (h : U.IsHermitian) :
    |pressure (couple L U) - (log D.Z + pressure U)| ≤ ‖L-leftOp A T D.mat‖ := by
  let E := Energy.ofHermitian _ h
  have he : (D.pair E).mat = leftOp A T D.mat + Cells.rightOp A T U := by
    rw [Energy.pair_mat,Cells.left_eq,Cells.right_eq,Energy.ofHermitian_mat]
  have hz : pressure (D.pair E).mat = log D.Z + pressure U := by
    rw [logZ,Energy.pair_Z,log_mul D.Z_pos.ne' E.Z_pos.ne',as_energy]
  rw [← hz]
  have hg := (D.pair E).pressure_lipschitz (Energy.ofHermitian _ (couple_h hl h))
  rw [as_energy,← logZ (D.pair E),he,Energy.ofHermitian_mat,couple,add_sub_add_right_eq_sub] at hg
  rwa [he,couple]

def radius (L : Op (A × T)) (R : Op (B × T)) (D : Energy A) (G : Energy B) :=
  2*(‖L-leftOp _ T D.mat‖ + ‖R-leftOp _ T G.mat‖ + log (Fintype.card T))

theorem compactify (hl : L.IsHermitian) (hr : R.IsHermitian) (D : Energy A) (G : Energy B)
    {U : Op T} (hu : U.IsHermitian) (h : loss L R U ≤ loss L R 0) :
    ∃ V : Op T,V.IsHermitian ∧ ‖V‖ ≤ radius L R D G ∧ loss L R V = loss L R U := by
  obtain ⟨c,hc⟩ := span_bound hu
  refine ⟨U-(c:ℂ) • 1,hu.sub (isHermitian_one.smul (by simp [IsSelfAdjoint])),hc.trans ?_,?_⟩
  · have hZ : pressure (0:Op T) = log (Fintype.card T) := by
      have he := logZ (zeroEnergy T)
      rwa [zeroEnergy_mat,zeroEnergy_Z] at he
    have hG := separated hr G (isHermitian_zero (n := T) (α := ℂ))
    have hD := separated hl D (isHermitian_zero (n := T) (α := ℂ))
    unfold loss at h;rw [neg_zero] at h
    unfold radius
    linarith [(abs_le.mp hD).2,(abs_le.mp hG).2,(abs_le.mp (separated hl D hu)).1,
      (abs_le.mp (separated hr G hu.neg)).1]
  unfold loss
  rw [show couple L (U-(c:ℂ) • 1) = couple L U - (c:ℂ) • 1 by
        rw [couple,couple,map_sub,map_smul,map_one,add_sub_assoc],
      show couple R (-(U-(c:ℂ) • 1)) = couple R (-U) - ((-c:ℝ):ℂ) • 1 by
        rw [couple,couple,map_neg,map_sub,map_smul,map_one,map_neg,Complex.ofReal_neg,neg_smul]
        abel,shift (couple_h hl hu),shift (couple_h hr hu.neg)]
  ring


end JointAreaLaws.Stitch
