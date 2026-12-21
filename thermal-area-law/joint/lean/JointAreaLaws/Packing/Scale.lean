import JointAreaLaws.Packing.Assembly

/-! Uniform constants for storage, the alphabet and the local norm allowance. All depend only on the parameters fixed before the instance is read. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Segment
variable {d R k m t : ℕ} {M : Mode}

def overhead (d R : ℕ) :=
  100000 * (2 * (3*17*R) * many R * components d (regionCap R) * 3)

structure Suitable (M : Mode) (d R t : ℕ) : Prop where
  radius : 0 < R
  enough : Enough M.a d R t
  alphabet : Fintype.card (Letter d R) ≤ M.L
  log_cost : log (Fintype.card (Letter d R)) * 1000000 ≤ M.L
  overhead_le : overhead d R ≤ M.L

theorem settings (d t : ℕ) (h : 0 < R) (fast : Bool) {c : ℝ} (hc : 0 ≤ c) :
    ∃ M : Mode, M.fast = fast ∧ M.c = c ∧ Suitable M d R t := by
  obtain ⟨a,ha⟩ := enough_exists d R t
  let N := Fintype.card (Letter d R)
  let L := 1000+⌈c+2⌉₊+N+⌈log N * 1000000⌉₊+overhead d R
  have hv : c+2 ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold L;omega))
  refine ⟨⟨fast,c,hc,a,L,by unfold L;omega,hv⟩,rfl,rfl,h,ha,?_,?_,?_⟩
  · change N ≤ L;unfold L;omega
  · change log N * 1000000 ≤ L
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold L;omega))
  change overhead d R ≤ L;unfold L;omega

variable (J : Job M d R t)

def width := J.plan.k
def height := depth R (width J) J.n
def rows := groups R (width J) J.n
abbrev Place := Fin (rows J)
abbrev System := Padded d R (width J) (rows J)

def geometry (hr : 0 < R) : Shape R (width J) J.Λ.length (rows J) :=
  arrange _ hr J.npos

theorem alphabet (hm : Suitable M d R t) : Plan.Alphabet (Letter d R) J.plan :=
  ⟨hm.alphabet,hm.log_cost⟩

theorem expense_le (hm : Suitable M d R t) :
    expense d R (width J) * (J.B:ℝ) ≤ J.plan.link J.B := by
  have hu : width J + 2 ≤ 17 * J.u := by
    have := J.wide;change 8*(2*J.u)+2 ≤ _;omega
  have hv : 100000 * expense d R (width J) ≤ J.plan.base := by
    calc
      _ ≤ 100000 * (2 * (3*(17*J.u)*R) * many R * components d (regionCap R) * 3) := by
        unfold expense span;gcongr
      _ = overhead d R * J.u := by unfold overhead;ring
      _ ≤ _ := Nat.mul_le_mul_right _ hm.overhead_le
  rw [Plan.link,le_div_iff₀ (by norm_num : (0:ℝ)<100000)]
  have ht : 100000*(expense d R (width J):ℝ) ≤ J.plan.base := by exact_mod_cast hv
  linarith [mul_le_mul_of_nonneg_right ht J.bpos.le]

def localRow (j : Place J) (close : Bool) :
    Row (Letter d R) (J.plan.Inner (Letter d R)) :=
  let r := circuit J.toSource (width J) j
  {r with bond := if close then 0 else r.bond}

theorem respects (hm : Suitable M d R t) (j : Place J) (close : Bool) :
    (localRow J j close).Valid (J.plan.link J.B) := by
  have hv := circuit_ok J.toSource (geometry J hm.radius) j
  have hh := expense_le J hm
  refine ⟨⟨hv.first.1,hv.first.2.1,hv.first.2.2.trans hh⟩,
    ⟨hv.core.1,hv.core.2.1,hv.core.2.2.trans hh⟩,
    ⟨hv.last.1,hv.last.2.1,hv.last.2.2.trans hh⟩,
    ⟨hv.west.1,hv.west.2.trans hh⟩,⟨hv.east.1,hv.east.2.trans hh⟩,?_⟩
  cases close
  · exact ⟨hv.bond.1,hv.bond.2.trans hh⟩
  exact ⟨Matrix.isHermitian_zero,(_root_.norm_zero).le.trans (J.plan.link_nn J.bpos.le)⟩

theorem final_row (hr : 0 < R) (j : Place J) :
    localRow J j (Merge.ending j) = circuit J.toSource (width J) j := by
  by_cases he : Merge.ending j = true
  · have hh : ¬ j.val+1 < rows J := by simpa [Merge.ending] using le_of_eq (of_decide_eq_true he).symm
    simp only [localRow,he,if_true,← no_wrap _ (geometry J hr) j hh];rfl
  simp only [localRow,if_neg he];rfl


end JointAreaLaws.Packing
