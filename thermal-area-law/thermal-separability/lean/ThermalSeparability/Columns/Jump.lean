import ThermalSeparability.Columns.Bridge

/-! Short-time locality identifies the two scalar functions up to a
linear mismatch. The operator approximation is used in both norms. -/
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

variable {P Q : Powers.Site X} {E : ℝ}

def Local (ρ : State X) (P : Powers.Site X) (t : ℝ) (U : Op X) (ε : ℝ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (F : I → Op X), Within P F →
    ‖col (act ρ t F - rotate U F)‖ ≤ ε*‖col F‖

structure FlowOn (ρ : State X) (P Q : Powers.Site X) (U : ℝ → Op X) (T E : ℝ) : Prop where
  cont : Continuous U
  unit : ∀ t, U t ∈ unitaryGroup X ℂ
  inside : ∀ t, Q.Contains (U t)
  rate : 0 ≤ E
  bound : ∀ t, |t| ≤ T → Local ρ P t (U t) (E*|t|)

theorem Local.left (k : Local ρ P t U E) (he : 0 ≤ E) (h : Within P F) (hf : Iso F) :
    matHsNorm (amp ρ (act ρ t F) - amp ρ (rotate U F)) ≤ E := by
  rw [← amp_sub]
  exact (size_op _ _).trans ((k _ F h).trans (mul_le_of_le_one_right he hf.contract))

theorem Local.right (k : Local ρ P t U E) (he : 0 ≤ E) (h : Within P F)
    (hf : Iso (reverse F)) :
    matHsNorm (rightAmp ρ (act ρ t F) - rightAmp ρ (rotate U F)) ≤ E := by
  have h' : Within P (reverse F) := fun i => Rotation.supports_adj (h i)
  have ee : rightAmp ρ (act ρ t F) - rightAmp ρ (rotate U F) =
      rightAmp ρ (act ρ t F - rotate U F) := by
    unfold rightAmp
    rw [←col_sub]
    congr 1;funext i;rw [Pi.sub_apply,Pi.sub_apply,Matrix.mul_sub]
  rw [ee,right_size,reverse_sub,act,reverse_rotate,reverse_rotate]
  exact (size_op _ _).trans ((k _ _ h').trans (mul_le_of_le_one_right he hf.contract))

omit [DecidableEq I] [DecidableEq X] in
theorem pair_cost {L R S : Matrix (I × X) X ℂ} (hl : matHsNorm L ≤ 1)
    (hr : matHsNorm (R-S) ≤ E) (a : ℂ) :
    ‖a*matInner L R - a*matInner L S‖ ≤ ‖a‖*E := by
  rw [← mul_sub,norm_mul,matInner,matInner,←trace_sub,←Matrix.mul_sub]
  exact mul_le_mul_of_nonneg_left ((inner_bound _ _).trans
    ((mul_le_of_le_one_left (matHsNorm_nonneg _) hl).trans hr)) (norm_nonneg _)

theorem integral_error {f g : ℝ → ℂ} (d : Continuous f) (c : Continuous g) (h : Integrable f)
    (he : 0 ≤ E) (k : ∀ v, ‖f v - g v‖ ≤ weightG v*E) :
    ‖(∫ v, f v) - (∫ v, g v)‖ ≤ 2*E := by
  have hm := integrable_angle (f:=fun v => f v-g v) (d.sub c) k
  have hg : Integrable g := by
    change Integrable (f-g) at hm
    simpa only [sub_sub_cancel] using h.sub hm
  rw [←integral_sub h hg]
  exact angle_bound (d.sub c) he k

theorem face_left (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (f : SupportedField P W) (k : Local ρ P t U E) (he : 0 ≤ E) :
    ‖face ρ V W 0 (axis t) - ∫ v : ℝ, bridge ρ V W U t v‖ ≤ 2*E := by
  have ca := density_cont ρ g.toField h.toField 0 (axis t)
  have cb := (bridge_diff ρ g.toField h.toField U t).continuous.comp Complex.continuous_ofReal
  have ea : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [Set.mem_Icc]
  have c0 := integrable_angle ca (density_bound hp g h ea (by simp))
  refine integral_error ca cb c0 he ?_
  intro v
  rw [density,Complex.ofReal_zero,zero_sub,orbit_start hp,orbit_left,bridge_bottom,
    show line v 0 = v by simp [line],scalar]
  rw [← show ‖kernel 1 v‖ = weightG v by rw [kernel_real,smooth,div_one,div_one,
    Complex.norm_real,norm_of_nonneg (weightG_pos _).le] ]
  exact pair_cost (g.left _ |>.size_eq ρ).le (k.left he (f _) (h.left _)) _

theorem face_right (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (fv : SupportedField Q V) (cov : Covariant ρ Q V)
    (f : SupportedField P W) (pq : P.Before Q) (k : Local ρ P t U E) (he : 0 ≤ E)
    (hu : Q.Contains U) :
    ‖face ρ V W (1/2) (axis t) - ∫ v : ℝ, bridge ρ V W U t (line v (1/2))‖ ≤ 2*(2*E) := by
  have ca := density_cont ρ g.toField h.toField (1/2) (axis t)
  have cb := (bridge_diff ρ g.toField h.toField U t).continuous.comp
    (by unfold line;fun_prop : Continuous fun v => line v (1/2))
  have ea : (1/2:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num [Set.mem_Icc]
  have c0 := integrable_angle ca (density_bound hp g h ea (by simp))
  refine integral_error ca cb c0 (by positivity) ?_
  intro v
  rw [density,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,orbit_stop hp,
    orbit_right,bridge_top hp fv (fun x => (f x).mono pq) cov hu]
  apply (pair_cost (by rw [right_size, (g.right _).size_eq])
    (k.right he (f _) (h.right _)) _).trans
  have h₁ : exp ((1/2:ℝ)^2) ≤ 2 := by
    have hn := weightG_floor (t:=1/2) (by norm_num)
    rw [weightG,exp_neg] at hn
    simpa using (le_inv_comm₀ (by norm_num) (exp_pos _)).mp hn
  rw [kernel_angle,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (weightG_pos v).le) he

theorem face_jump (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (fv : SupportedField Q V) (cov : Covariant ρ Q V) (f : SupportedField P W)
    (pq : P.Before Q) (k : Local ρ P t U E) (he : 0 ≤ E) (hu : Q.Contains U) :
    ‖face ρ V W 0 (axis t) - face ρ V W (1/2) (axis t)‖ ≤ 6*E := by
  have a := face_left hp g h f k he
  have b := face_right hp g h fv cov f pq k he hu
  rw [bridge_move ρ g.toField h.toField] at a
  rw [norm_sub_rev] at b
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a b).trans_eq (by ring))

end ThermalSeparability.Columns
