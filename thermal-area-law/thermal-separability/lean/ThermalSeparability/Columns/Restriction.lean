import ThermalSeparability.Columns.Jump
import ThermalSeparability.Scalar

/-! Inclusion of a supported column is isometric on both boundaries.
At the midpoint it decreases the norm, by the scalar KMS inequality. -/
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

def pull (P : Powers.Site X) : Op X →ₗ[ℂ] Op P.L where
  toFun M := M.submatrix (fun i => P.split (i,Classical.arbitrary _))
    (fun i => P.split (i,Classical.arbitrary _))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def localize (P : Powers.Site X) (F : I → Op X) := fun i => pull P (F i)
def extend (P : Powers.Site X) (G : I → Op P.L) := fun i => P.inc (G i)

theorem pull_inc (P : Powers.Site X) (M : Op P.L) : pull P (P.inc M) = M := by
  ext i j : 1
  simp [pull,Powers.Site.inc,includeAt,onFactor_apply,kroneckerMap_apply]

omit [Fintype I] [DecidableEq I] in
theorem Within.extend_local (h : Within P F) : extend P (localize P F) = F := by
  funext i
  obtain ⟨M,e⟩ := h i
  unfold extend localize
  rw [←e,pull_inc]

omit [Fintype I] [DecidableEq I] in
theorem extend_reverse (P : Powers.Site X) (D : I → Op P.L) :
    reverse (extend P D) = extend P (reverse D) :=
  funext fun _ => (embed_star P.inc _).symm

omit [Fintype I] [DecidableEq I] in
theorem extend_sub (P : Powers.Site X) (D H : I → Op P.L) :
    extend P (D-H) = extend P D - extend P H :=
  funext fun _ => map_sub _ _ _

omit [Fintype I] [DecidableEq I] in
theorem Within.sub (h : Within P F) (k : Within P G) : Within P (F-G) :=
  fun i => Rotation.supports_sub (h i) (k i)

omit [DecidableEq I] in
theorem size_extend (ρ : State X) (P : Powers.Site X) (D : I → Op P.L) :
    size ρ (extend P D) = size (P.red ρ) D := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (extend P D)^2 = size (P.red ρ) D^2
  rw [size_sq,size_sq,col_cross,col_cross,←P.mean,map_sum]
  simp only [map_mul,embed_star,extend]

omit [DecidableEq I] in
theorem left_same (h : ρ.Faithful) (P : Powers.Site X) (D : I → Op P.L) (t : ℝ) :
    matHsNorm (weigh ρ (extend P D) (axis t)) =
      matHsNorm (weigh (P.red ρ) D (axis t)) := by
  rw [weigh_left h,weigh_left (P.faithful h),size_extend]

omit [DecidableEq I] in
theorem right_same (h : ρ.Faithful) (P : Powers.Site X) (D : I → Op P.L) (t : ℝ) :
    matHsNorm (weigh ρ (extend P D) (edge t)) =
      matHsNorm (weigh (P.red ρ) D (edge t)) := by
  rw [weigh_right h,weigh_right (P.faithful h),extend_reverse,size_extend]

theorem site_sandwich (h : ρ.Faithful) (P : Powers.Site X) (M : Op P.L) :
    matHsNorm (sandwich ρ (P.inc M))^2 ≤ matHsNorm (sandwich (P.red ρ) M)^2 := by
  have k := kms_mono (faithful_relabel h P.split) M
  rw [kms_square,kms_square] at k
  have e : (sandwich ρ (P.inc M)).submatrix P.split P.split =
      sandwich (ρ.relabel P.split) (fstOp _ _ M) := by
    rw [sandwich,sandwich,ThermalSeparability.cp_relabel,←submatrix_mul_equiv _ _ _ P.split,
      ←submatrix_mul_equiv _ _ _ P.split]
    simp [Powers.Site.inc,includeAt,onFactor_apply,submatrix_submatrix,fst_eq]
  rw [←hs_reindex _ P.split P.split,e]
  exact k

omit [DecidableEq I] in
theorem center_smaller (h : ρ.Faithful) (P : Powers.Site X) (D : I → Op P.L) :
    matHsNorm (weigh ρ (extend P D) (1/4)) ≤ matHsNorm (weigh (P.red ρ) D (1/4)) := by
  apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
  rw [weigh,weigh,norm_sq,norm_sq,show (1/2-1/4:ℂ) = 1/4 by norm_num]
  exact sum_le_sum fun i _ => site_sandwich h P (D i)

omit [DecidableEq I] in
theorem Within.left_same (h : Within P F) (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (weigh ρ F (axis t)) = matHsNorm (weigh (P.red ρ) (localize P F) (axis t)) :=
  (congrArg (fun G => matHsNorm (weigh ρ G (axis t))) h.extend_local.symm).trans
    (Columns.left_same hp P _ _)

omit [DecidableEq I] in
theorem Within.right_same (h : Within P F) (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (weigh ρ F (edge t)) = matHsNorm (weigh (P.red ρ) (localize P F) (edge t)) :=
  (congrArg (fun G => matHsNorm (weigh ρ G (edge t))) h.extend_local.symm).trans
    (Columns.right_same hp P _ _)

end ThermalSeparability.Columns
