import ThermalSeparability.Columns.Faces
import ThermalSeparability.Analysis.Shift

/-! Replace full dynamics by a local conjugation inside both scalar
integrals. The resulting integrals agree exactly by a contour shift. -/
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

def Within (P : Powers.Site X) (F : I → Op X) := ∀ i, P.Contains (F i)

def SupportedField (P : Powers.Site X) (W : ℂ → I → Op X) := ∀ z, Within P (W z)

omit [Fintype I] [DecidableEq I] in
theorem Within.mono {Q : Powers.Site X} (h : Within P F) (k : P.Before Q) :
    Within Q F := fun i => (h i).mono k

omit [Fintype I] [DecidableEq I] in
theorem Within.conjugate (h : Within P F) (k : P.Contains U) : Within P (rotate U F) :=
  fun i => (k.mul (h i)).mul (Rotation.supports_adj k)

def bridge (ρ : State X) (V W : ℂ → I → Op X) (U : Op X) (t : ℝ) (z : ℂ) :=
  kernel 1 z * ρ.mean ((col (V (star z*Complex.I)))ᴴ *
    col (rotate U (W (z*Complex.I+axis t))))

omit [DecidableEq I] in
theorem bridge_diff (ρ : State X) (g : Field V) (h : Field W) (U : Op X) (t : ℝ) :
    Differentiable ℂ (bridge ρ V W U t) := by
  have a : Entire (fun z => (col (V (star z*Complex.I)))ᴴ) := by
    intro i j
    exact conjugate_diff ((g.entire j i).comp (differentiable_id.mul (differentiable_const _)))
  have b : Entire (fun z => col (rotate U (W (z*Complex.I+axis t)))) :=
    fun i j => ((h.rotate U).entire i j).comp
      ((differentiable_id.mul (differentiable_const _)).add (differentiable_const _))
  exact (kernel_diff _).mul (((Entire.const ρ.mat).mul (a.mul b)).trace)

theorem bridge_move (ρ : State X) (g : Field V) (h : Field W) (U : Op X) (t : ℝ) :
    (∫ v : ℝ, bridge ρ V W U t v) = ∫ v : ℝ, bridge ρ V W U t (line v (1/2)) := by
  obtain ⟨K,hK,hk⟩ := g.col_bound 1 zero_le_one
  obtain ⟨B,hB,hb⟩ := (h.rotate U).col_bound 1 zero_le_one
  apply integral_shift (bridge_diff ρ g h U t) (M:=exp 1*(K*B))
  intro z hl hr
  have a := hk (star z*Complex.I) (by simp [abs_of_nonneg hl];linarith)
  have b := hb (z*Complex.I+axis t) (by simp [abs_of_nonneg hl];linarith)
  rw [bridge,norm_mul,kernel_size zero_lt_one,smooth,div_one,div_one,div_one,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weightG_pos _).le
  apply mul_le_mul (exp_le_exp.mpr (by nlinarith)) _ (norm_nonneg _) (exp_pos _).le
  apply (ρ.mean_bound _).trans
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact mul_le_mul a b (norm_nonneg _) hK

omit [Fintype I] [DecidableEq I] in
theorem flip_pair (hp : ρ.Faithful) {L R : Op X} (hl : P.Contains L) (hr : P.Contains R) :
    ρ.mean ((liftPower P ρ 1 * L * liftPower P ρ (-1))ᴴ * R) = ρ.mean (R * Lᴴ) := by
  obtain ⟨A,rfl⟩ := hl
  obtain ⟨B,rfl⟩ := hr
  simp only [liftPower,←map_mul,←embed_star,P.mean]
  rw [conjTranspose_mul,conjTranspose_mul,cp_star,cp_star,star_neg,star_one,State.mean,State.mean]
  simp only [← Matrix.mul_assoc,←cp_one (P.red ρ)]
  rw [cp_mul,add_neg_cancel,cp_full _ (P.faithful hp),one_mul,trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B,Matrix.mul_assoc,trace_mul_comm Aᴴ,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem right_scalar (ρ : State X) (F G : I → Op X) :
    matInner (rightAmp ρ F) (rightAmp ρ G) = ∑ i, ρ.mean (G i*(F i)ᴴ) := by
  rw [matInner,rightAmp,rightAmp,col_cross,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul,root_star,←Matrix.mul_assoc,Matrix.mul_assoc _ (ρ.eval sqrt) (ρ.eval sqrt),
    root_sq,trace_mul_cycle,State.mean]
  rw [trace_mul_cycle];simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem left_scalar (ρ : State X) (F G : I → Op X) :
    scalar ρ F G = ∑ i, ρ.mean ((F i)ᴴ*G i) := by
  simp only [scalar_eq,col_cross,State.mean,Matrix.mul_sum,trace_sum]

omit [DecidableEq I] in
theorem bridge_top (hp : ρ.Faithful) (g : SupportedField P V) (h : SupportedField P W)
    (e : Covariant ρ P V) (k : P.Contains U) (t v : ℝ) :
    bridge ρ V W U t (line v (1/2)) = kernel 1 (line v (1/2)) *
      matInner (rightAmp ρ (V (axis v-1/2)))
        (rightAmp ρ (rotate U (W (axis (v+t)-1/2)))) := by
  have a : star (line v (1/2))*Complex.I = 1+(axis v-1/2) := by
    apply Complex.ext <;> simp;norm_num
  have b : line v (1/2)*Complex.I+axis t = axis (v+t)-1/2 := by
    apply Complex.ext <;> simp
  rw [bridge,a,b,← scalar_eq,left_scalar,right_scalar]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [e]
  exact flip_pair hp (g _ i) ((h _).conjugate k i)

omit [DecidableEq I] in
theorem bridge_bottom (ρ : State X) (V W : ℂ → I → Op X) (U : Op X) (t v : ℝ) :
    bridge ρ V W U t v = kernel 1 v * scalar ρ (V (axis v)) (rotate U (W (axis (v+t)))) := by
  simp only [bridge,Complex.star_def,Complex.conj_ofReal,scalar_eq,axis,Complex.ofReal_add,add_mul]

end ThermalSeparability.Columns
