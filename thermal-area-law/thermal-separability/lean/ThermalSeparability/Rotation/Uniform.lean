import ThermalSeparability.Rotation.Price
import ThermalSeparability.Columns.Integrated

/-! The price of distributing one unitary rotation over a list of
cuts. The same bound applies to the surviving marginal, by scalar
KMS monotonicity. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

variable {L : List (Powers.Site B)} {K : ℝ}

def bare (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (P : Powers.Site B) :
    Cut (A × B) := ⟨P.add A,P.add A,.refl _⟩

def angle (L : List (Powers.Site B)) (v : ℝ) := axis (-v)/(L.length:ℂ)

def drive (ρ : State (A × B)) (L : List (Powers.Site B)) (v : ℝ) :=
  physical ρ L (angle L v)
def undo (ρ : State (A × B)) (L : List (Powers.Site B)) (v : ℝ) :=
  buffers ρ L (angle L v)

omit [Nonempty A] [Fintype B] [DecidableEq B] in
theorem angle_eq (L : List (Powers.Site B)) (v : ℝ) :
    angle L v = axis (-v/L.length) := by
  unfold angle axis;push_cast;ring

theorem drive_unit (h : ρ.Faithful) (L : List (Powers.Site B)) (v : ℝ) :
    drive ρ L v ∈ unitaryGroup _ ℂ := by
  unfold drive
  rw [angle_eq]
  generalize -v/(L.length:ℝ) = y
  unfold physical
  induction L with
  | nil => exact one_mem _
  | cons p L ih => exact (unitaryGroup _ ℂ).mul_mem (lp_isometry h _ _) ih

theorem drive_inside (h : ∀ p ∈ L, p.Before Q) (ρ : State (A × B)) (v : ℝ) :
    (Q.add A).Contains (drive ρ L v) := by
  unfold drive physical
  generalize angle L v = y
  induction L with
  | nil => exact .one _
  | cons p L ih =>
    exact ((α_support ..).mono (h _ List.mem_cons_self).add).mul
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem undo_form (h : ρ.Faithful) (L : List (Powers.Site B)) (v : ℝ) :
    ∃ M ∈ unitaryGroup B ℂ, undo ρ L v = sndOp A B M := by
  unfold undo buffers
  rw [angle_eq]
  generalize -v/(L.length:ℝ) = y
  generalize L.reverse = R
  induction R with
  | nil => exact ⟨1,one_mem _,(map_one _).symm⟩
  | cons p R ih =>
    obtain ⟨M,hm,e⟩ := ih
    let Z := cp ((p.skip A).red ρ) (-axis y)
    have hz : Z ∈ unitaryGroup _ ℂ := Columns.cp_negative_unit ((p.skip A).faithful h) _
    refine ⟨p.inc Z * M,(unitaryGroup _ ℂ).mul_mem (embed_unitary _ hz) hm,?_⟩
    rw [List.map_cons,List.prod_cons,e,map_mul,β,liftPower,p.skip_inc]

theorem plan_eq (ρ : State (A × B)) (L : List (Powers.Site B)) (v : ℝ) :
    path ρ 0 1 (axis (-v/L.length)) (waiting 1 (L.map (bare A))) = drive ρ L v := by
  simp only [path,waiting,List.map_map,Function.comp_def,fixed,bare,div_one,Complex.ofReal_one,
    one_mul,drive,physical,α,angle_eq]

/-- Relative entropy cost for the equal-weight rotations used on each strip. -/
theorem drive_entropy (h : ρ.Faithful) (g : nested L)
    (k : Powers.Budget (L.map (bare A)) (ρ.eval log) K) (v : ℝ) :
    (tilted ρ (drive_unit h L v)).entropy ρ ≤ 16*K*(v/L.length)^2 := by
  have n : Nested (waiting 1 (L.map (bare A))) := by
    rw [Nested,waiting,List.pairwise_map,List.pairwise_map]
    exact g.imp fun h => h.add
  have d := path_entropy h (k 0 1 zero_lt_one _ (waiting_layout _ _ _) n) (-v/L.length)
  rw [tilted_entropy,plan_eq,neg_div,neg_sq] at d
  rwa [tilted_entropy]

theorem drive_error (h : ρ.Faithful) (g : nested L)
    (k : Powers.Budget (L.map (bare A)) (ρ.eval log) K) (v : ℝ) :
    matHsNorm (drive ρ L v * ρ.eval sqrt - ρ.eval sqrt * drive ρ L v)^2 ≤
      16*K*(v/L.length)^2 := by
  have d := drive_entropy h g k v
  rw [tilted_entropy] at d
  exact (rotation_hellinger h (drive_unit h L v)).trans d

omit [Nonempty A] in
theorem commutator (ρ : State B) {M : Op B} (h : M ∈ unitaryGroup B ℂ) :
    matHsNorm (M * ρ.eval sqrt - ρ.eval sqrt * M)^2 = 2*(1-kmsValue ρ M) := by
  rw [hs_diff_unit _ _ ((matHsNorm_mul_unitary_left h _).trans (root_hs _))
    ((matHsNorm_mul_unitary_right h _).trans (root_hs _)),conjTranspose_mul,root_star,
    kmsValue,←Matrix.mul_assoc _ (ρ.eval sqrt) M]

omit [Nonempty A] in
theorem commutator_mono {ρ : State B} (h : ρ.Faithful) (P : Powers.Site B)
    {M : Op P.L} (hm : M ∈ unitaryGroup _ ℂ) :
    matHsNorm (M * (P.red ρ).eval sqrt - (P.red ρ).eval sqrt * M)^2 ≤
    matHsNorm (P.inc M * ρ.eval sqrt - ρ.eval sqrt * P.inc M)^2 := by
  rw [commutator _ hm,commutator _ (embed_unitary _ hm),kms_square,kms_square]
  linarith only [Columns.site_sandwich h P M]

end ThermalSeparability.Rotation
