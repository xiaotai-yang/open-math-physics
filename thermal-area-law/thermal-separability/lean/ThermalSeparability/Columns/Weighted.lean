import ThermalSeparability.Columns.Field

/-! The two Hilbert--Schmidt boundary norms, in explicit matrix
coordinates. The column bound is used on one side and the row bound
on the other. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

def rightAmp (ρ : State X) (F : I → Op X) := col (fun i => ρ.eval sqrt * F i)
def act (ρ : State X) (t : ℝ) (F : I → Op X) := rotate (cp ρ (-axis t)) F
def rel (ρ : State X) (z : ℂ) (F : I → Op X) := fun i => cp ρ z * F i * cp ρ (-z)
def orbit (ρ : State X) (W : ℂ → I → Op X) (v : ℝ) (z : ℂ) :=
  weigh ρ (W (axis v-z)) z

omit [Fintype I] [DecidableEq I] in
theorem cp_negative_unit (hp : ρ.Faithful) (t : ℝ) :
    cp ρ (-axis t) ∈ unitaryGroup _ ℂ := by
  rw [← cp_axis_star]
  exact unitaryGroup_conjTranspose (cp_unitary ρ hp t)

omit [Fintype I] [DecidableEq I] in
theorem act_eq (ρ : State X) (t : ℝ) (F : I → Op X) :
    act ρ t F = fun i => cp ρ (-axis t) * F i * cp ρ (axis t) := by
  rw [act,← cp_axis_star]
  funext i
  rw [rotate,conjTranspose_conjTranspose]

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem reverse_rotate (U : Op X) (F : I → Op X) :
    reverse (rotate U F) = rotate U (reverse F) := by
  funext i
  simp only [reverse,rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem reverse_sub (F G : I → Op X) : reverse (F-G) = reverse F - reverse G := by
  funext i;simp [reverse]

omit [Fintype I] [DecidableEq I] in
theorem left_axis (ρ : State X) (t : ℝ) (F : I → Op X) :
    weigh ρ F (-axis t) = amp ρ (act ρ t F) := by
  rw [weigh,amp,act_eq,←col_mul]
  congr 1
  funext i
  rw [Matrix.mul_assoc _ (cp _ _) (ρ.eval sqrt),←cp_half,cp_mul,
    show (1/2:ℂ) - -axis t = axis t+1/2 by ring]

omit [Fintype I] [DecidableEq I] in
theorem right_axis (ρ : State X) (t : ℝ) (F : I → Op X) :
    weigh ρ F (1/2-axis t) = rightAmp ρ (act ρ t F) := by
  rw [weigh,rightAmp,act_eq]
  congr 1
  funext i
  rw [sub_sub_cancel,← cp_half,← Matrix.mul_assoc,← Matrix.mul_assoc,cp_mul,sub_eq_add_neg]

omit [Fintype I] [DecidableEq I] in
theorem weigh_sub (ρ : State X) (F G : I → Op X) (z : ℂ) :
    weigh ρ (F-G) z = weigh ρ F z - weigh ρ G z := by
  rw [weigh,weigh,weigh,← col_sub]
  congr 1
  funext i
  simp [Matrix.mul_sub,Matrix.sub_mul]

omit [DecidableEq I] in
theorem right_size (ρ : State X) (F : I → Op X) :
    matHsNorm (rightAmp ρ F) = size ρ (reverse F) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [rightAmp,norm_sq]
  change _ = size ρ (reverse F)^2
  rw [size_sum]
  apply sum_congr rfl
  intro i _
  rw [← matHsNorm_conjTranspose,conjTranspose_mul,root_star];rfl

omit [DecidableEq I] in
theorem act_size (hp : ρ.Faithful) (t : ℝ) (F : I → Op X) :
    size ρ (act ρ t F) = size ρ F := by
  have he : cp ρ (axis t) * ρ.eval sqrt = ρ.eval sqrt * cp ρ (axis t) := by
    rw [←cp_half,cp_mul,cp_mul,add_comm]
  have hn : cp ρ (axis t) ∈ unitaryGroup X ℂ := cp_unitary _ hp t
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  change size ρ (act ρ t F)^2 = size ρ F ^ 2
  rw [size_sum,size_sum,act_eq]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc _ (cp _ _) (ρ.eval sqrt),he,← Matrix.mul_assoc,
    matHsNorm_mul_unitary_right hn,Matrix.mul_assoc,matHsNorm_mul_unitary_left (cp_negative_unit hp _)]

omit [DecidableEq I] in
theorem weigh_left (hp : ρ.Faithful) (t : ℝ) (F : I → Op X) :
    matHsNorm (weigh ρ F (axis t)) = size ρ F := by
  rw [show axis t = -axis (-t) by simp [axis],left_axis]
  exact act_size hp _ _

omit [DecidableEq I] in
theorem weigh_right (hp : ρ.Faithful) (t : ℝ) (F : I → Op X) :
    matHsNorm (weigh ρ F (edge t)) = size ρ (reverse F) := by
  rw [show edge t = 1/2-axis (-t) by simp [axis,edge,line],right_axis,right_size,
    act,reverse_rotate]
  exact act_size hp _ _

variable {M : ℂ → I → Op X}
theorem interpolate (hp : ρ.Faithful) (h : Field M) {K : ℝ} (hk : 0 ≤ K)
    (hl : ∀ t, size ρ (M (axis t)) ≤ K)
    (hr : ∀ t, size ρ (reverse (M (edge t))) ≤ K) {z : ℂ} (hz : 0 ≤ z.re) (hz' : z.re ≤ 1/2) :
    matHsNorm (weigh ρ (M z) z) ≤ K := by
  have hh := h.weighted hp
  obtain ⟨b,hb,k⟩ := hh.hs_bound 1 zero_le_one
  refine hs_lines (M:=fun z => weigh ρ (M z) z) hk hh.entire
    ⟨b,hb,fun z h₀ h₁ => k _ (by rw [abs_of_nonneg h₀]; linarith)⟩
    (fun t => ?_) (fun t => ?_) hz hz'
  · rw [weigh_left hp];exact hl t
  rw [weigh_right hp]; exact hr t

end ThermalSeparability.Columns
