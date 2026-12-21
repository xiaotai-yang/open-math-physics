import ThermalSeparability.Columns.Restriction

/-! The canonical isometry as an operation on weighted matrices.
After a common imaginary rotation the error is the very same norm
difference between the two edges. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

open MeasureTheory Powers
variable {V W : ℂ → I → Op X} {r t v : ℝ} {z : ℂ}

variable {P : Powers.Site X}

def switched (ρ : State X) (F : I → Op X) :=
  fun i => invRoot ρ * F i * ρ.eval sqrt

def recovery (ρ : State X) (P : Powers.Site X) (F : I → Op X) :=
  rightAmp ρ (extend P (switched (P.red ρ) (localize P F)))

def gap (ρ : State X) (P : Powers.Site X) (F : I → Op X) :=
  matHsNorm (amp ρ F - recovery ρ P F)

omit [Fintype I] [DecidableEq I] in
theorem switched_edge (_hp : ρ.Faithful) (F : I → Op X) (t : ℝ) :
    weigh ρ (switched ρ F) (1/2-axis t) = weigh ρ F (-axis t) := by
  rw [weigh,weigh]
  congr 1;funext i
  rw [switched,invRoot,←cp_half]
  simp only [←Matrix.mul_assoc]
  rw [cp_mul,show 1/2-axis t+ -(1/2) = -axis t by ring,
    Matrix.mul_assoc _ (cp ρ (1/2)),cp_mul,sub_sub_cancel,sub_neg_eq_add]

omit [Fintype I] [DecidableEq I] in
theorem switched_start (hp : ρ.Faithful) (F : I → Op X) :
    rightAmp ρ (switched ρ F) = amp ρ F := by
  rw [rightAmp,amp,← col_mul]
  congr 1;funext i
  rw [switched,invRoot,←cp_half,←Matrix.mul_assoc,←Matrix.mul_assoc,
    cp_mul,add_neg_cancel,cp_full _ hp,one_mul]

omit [DecidableEq I] in
theorem common (hp : ρ.Faithful) (F G : I → Op X) (t : ℝ) :
    matHsNorm (weigh ρ F (-axis t) - weigh ρ G (1/2-axis t)) =
      matHsNorm (amp ρ F - rightAmp ρ G) := by
  rw [weigh,weigh,amp,rightAmp,←col_mul,←col_sub,←col_sub]
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  refine sum_congr rfl fun i _ => ?_
  have e : cp ρ (-axis t) * F i * cp ρ (1/2- -axis t) -
      cp ρ (1/2-axis t) * G i * cp ρ (1/2-(1/2-axis t)) =
      cp ρ (-axis t) * (F i * ρ.eval sqrt - ρ.eval sqrt * G i) * cp ρ (axis t) := by
    rw [←cp_half,Matrix.mul_sub,Matrix.sub_mul,←Matrix.mul_assoc (cp _ _) (cp _ _) (G i),
      cp_mul,show -axis t+1/2=1/2-axis t by ring,sub_sub_cancel]
    simp only [Matrix.mul_assoc,cp_mul,sub_neg_eq_add]
  simp only [Pi.sub_apply,e,matHsNorm_mul_unitary_right
    (show cp ρ (axis t) ∈ unitaryGroup _ ℂ from cp_unitary _ hp _),
    matHsNorm_mul_unitary_left (cp_negative_unit hp _)]

omit [DecidableEq I] in
theorem eq_local_left (hp : ρ.Faithful) (k : Within P F) (g : Within P G) (t : ℝ) :
    matHsNorm (weigh ρ F (-axis t) - weigh ρ G (-axis t)) =
      matHsNorm (weigh (P.red ρ) (localize P F) (-axis t) -
        weigh (P.red ρ) (localize P G) (-axis t)) := by
  have e : localize P (F-G) = localize P F - localize P G := funext fun _ => map_sub _ _ _
  rw [←weigh_sub,←weigh_sub,←e,show -axis t = axis (-t) by simp [axis]]
  exact (k.sub g).left_same hp _

omit [DecidableEq I] in
theorem eq_local_right (hp : ρ.Faithful) (k : Within P F) (g : Within P G) (t : ℝ) :
    matHsNorm (weigh ρ F (1/2-axis t) - weigh ρ G (1/2-axis t)) =
      matHsNorm (weigh (P.red ρ) (localize P F) (1/2-axis t) -
        weigh (P.red ρ) (localize P G) (1/2-axis t)) := by
  have e : localize P (F-G) = localize P F - localize P G := funext fun _ => map_sub _ _ _
  rw [←weigh_sub,←weigh_sub,←e,show 1/2-axis t = edge (-t) by simp [axis,edge,line];ring]
  exact (k.sub g).right_same hp _

omit [DecidableEq I] in
theorem path_error (hp : ρ.Faithful) (hf : Within P F)
    {L R : I → Op X} (hl : Within P L) (hr : Within P R) (t : ℝ) :
    gap ρ P F ≤
      matHsNorm (weigh ρ F (-axis t) - weigh ρ L (-axis t)) +
      matHsNorm (weigh (P.red ρ) (localize P L) (-axis t) -
        weigh (P.red ρ) (localize P R) (1/2-axis t)) +
      matHsNorm (weigh ρ R (1/2-axis t) - weigh ρ F (-axis t)) := by
  let D := switched (P.red ρ) (localize P F)
  have hd : Within P (extend P D) := fun i => ⟨_,rfl⟩
  have he : localize P (extend P D) = D := funext fun _ => pull_inc _ _
  rw [gap,recovery,←common hp _ _ t]
  let A := weigh ρ F (-axis t)
  let B := weigh ρ R (1/2-axis t)
  let C := weigh ρ (extend P D) (1/2-axis t)
  have ht := hs_triangle A B C
  unfold A B C at ht
  rw [eq_local_right hp hr hd,he,show D = switched (P.red ρ) (localize P F) from rfl,switched_edge (P.faithful hp)] at ht
  rw [eq_local_left hp hf hl]
  have r (U V : Matrix (I × X) X ℂ) : matHsNorm (U-V) = matHsNorm (V-U) := by
    simp only [matHsNorm,matHsNormSq_eq_sum,Matrix.sub_apply,norm_sub_rev (U _ _) (V _ _)]
  rw [r (weigh ρ R (1/2-axis t))]
  apply ht.trans
  have k := hs_triangle (weigh (P.red ρ) (localize P F) (-axis t))
    (weigh (P.red ρ) (localize P L) (-axis t))
    (weigh (P.red ρ) (localize P R) (1/2-axis t))
  have j (U V : Matrix (I × P.L) P.L ℂ) : matHsNorm (U-V) = matHsNorm (V-U) := by
    simp only [matHsNorm,matHsNormSq_eq_sum,Matrix.sub_apply,norm_sub_rev (U _ _) (V _ _)]
  rw [add_comm, j (weigh (P.red ρ) (localize P R) (1/2-axis t))]
  exact add_le_add k le_rfl

end ThermalSeparability.Columns
