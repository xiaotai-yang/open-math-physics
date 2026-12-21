import ThermalSeparability.Columns.Approximation
import ThermalSeparability.Analysis.EdgesTogether

/-! Endpoint equality and midpoint compression transfer the precision
of the full-system comparison to the two edges of the marginal. -/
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
variable {δ T E : ℝ} {L : ℝ → Op X} {P Q : Powers.Site X}

variable {γ η : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem Field.localize {M : ℂ → I → Op X} (h : Field M) (Q : Powers.Site X) :
    Field (fun z => Columns.localize Q (M z)) where
  diff i := (pull Q).toContinuousLinearMap.differentiable.comp (h.diff _)
  bound r hr := by
    obtain ⟨b,hb,k⟩ := h.bound r hr
    exact ⟨_,mul_nonneg (norm_nonneg (pull Q).toContinuousLinearMap) hb,
      fun z hz i => ((pull Q).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (k z hz i) (norm_nonneg _))⟩

omit [DecidableEq I] in
theorem interior_eq (ρ : State X) (h : Field W) (hl : Continuous L) (Q : Powers.Site X)
    (δ T v : ℝ) (z : ℂ) :
    interior ρ Q W δ T L v z = ∫ t in -T..T,
      kernel δ (t+z*Complex.I) •
        weigh (Q.red ρ) (localize Q (rotate (L t) (W (axis (v+t)-z)))) z := by
  let c := (weighMap I (Q.red ρ) z).comp (chooseMap I Q)
  have eq := c.intervalIntegral_comp_comm
    ((integrand_time h hl δ v z).intervalIntegrable (-T) T (μ:=volume))
  simp only [integrand,map_smul] at eq
  exact eq.symm

theorem crude_inside (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (pq : P.Before Q) (l : FlowOn ρ P Q L T E) (hd : 0 < δ) (ht : 0 ≤ T)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (v : ℝ) :
    matHsNorm (interior ρ Q W δ T L v z) ≤ 4*costG δ := by
  rw [interior_eq ρ hw.toField l.cont]
  apply le_trans _ (mul_one (4*costG δ)).le
  have c : Continuous fun t : ℝ => W (axis (v+t)-z) :=
    hw.cont.comp (by unfold axis;fun_prop)
  have e : Continuous fun t : ℝ => rotate (L t) (W (axis (v+t)-z)) :=
    continuous_pi fun i => (l.cont.mul ((continuous_apply i).comp c)).mul l.cont.matrix_conjTranspose
  have b := (weighMap I (Q.red ρ) z).continuous.comp ((chooseMap I Q).continuous.comp e)
  refine through_kernel b zero_le_one (fun t _ => ?_) hd ht hl hr
  let F := fun z => rotate (L t) (W (axis (v+t)-z))
  have hs (z : ℂ) : Within Q (F z) := ((h _).mono pq).conjugate (l.inside t)
  have hv := ((hw.toField.shift (axis (v+t))).rotate (L t)).localize Q
  refine interpolate (Q.faithful hp) hv zero_le_one ?_ ?_ hl hr
  · intro s
    rw [←weigh_left (Q.faithful hp) s,← (hs _).left_same hp s,weigh_left hp]
    unfold F
    rw [show axis (v+t)-axis s = axis (v+t-s) by simp [axis,sub_mul]]
    exact ((hw.left _).rotate (l.unit t)).size_eq ρ |>.le
  · intro s
    rw [←weigh_right (Q.faithful hp) s,← (hs _).right_same hp s,weigh_right hp]
    unfold F
    rw [show axis (v+t)-edge s = axis (v+t-s)-1/2 by unfold axis edge line;push_cast;ring,
      reverse_rotate]
    exact ((hw.right _).rotate (l.unit t)).size_eq ρ |>.le

def anchor (ρ : State X) (W : ℂ → I → Op X) (δ T v : ℝ) := matHsNorm (target ρ W δ T v)

theorem peak_inside (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (pq : P.Before Q) (l : FlowOn ρ P Q L T E) (hd : 0 < δ) (ht : 0 ≤ T)
    (he : tolerance δ T E ≤ η) (v : ℝ) :
    let H := interior ρ Q W δ T L v
    let N := anchor ρ W δ T v
    (∀ t, |t| ≤ T/2 → matHsNorm (H (axis t)) ≤ N+η ∧ matHsNorm (H (edge t)) ≤ N+η) ∧
    N - matHsNorm (H (1/4)) ≤ η := by
  intro H N
  have hv := smoothed_local hw.toField h pq l δ v
  have eq (z : ℂ) (a : 0 ≤ z.re) (b : z.re ≤ 1/2) (c : |z.im| ≤ T/2) :
      |matHsNorm (amplitude ρ W δ T L v z) - N| ≤ η :=
    (hs_difference _ _).trans ((approximation hp hw h l hd ht a b c _).trans he)
  constructor
  · intro t kt
    have x := (abs_le.mp (eq (axis t) (by simp) (by simp) (by simpa))).2
    have y := (abs_le.mp (eq (edge t) (by simp) (by simp) (by simpa))).2
    unfold amplitude at x y
    rw [(hv _).left_same hp] at x
    rw [(hv _).right_same hp] at y
    unfold H interior
    constructor <;> linarith
  have m := (abs_le.mp (eq (1/4) (by norm_num) (by norm_num) (by simp;linarith))).1
  have hc := center_smaller hp Q (localize Q (smoothed W δ T L v (1/4)))
  rw [(hv _).extend_local] at hc
  unfold H interior
  unfold amplitude at m
  linarith

theorem stable (hp : ρ.Faithful) (hw : Balanced W) (h : SupportedField P W)
    (pq : P.Before Q) (l : FlowOn ρ P Q L T E) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (ht : 1 ≤ T) (he : tolerance δ T E ≤ η) (he' : η ≤ 1)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (hy : γ ≤ η)
    (hs : exp (-γ*exp T/4)*(4*costG δ) ≤ η) (v : ℝ) :
    ∫ t in -(δ/2)..δ/2, Analysis.oscillation (interior ρ Q W δ T L v) t ≤ varCost*η := by
  have h₀ := zero_le_one.trans ht
  have k {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) := crude_inside hp hw h pq l hd h₀ hl hr
  obtain ⟨a,b⟩ := peak_inside hp hw h pq l hd h₀ he v
  have hn : 0 ≤ anchor ρ W δ T v := matHsNorm_nonneg _
  have hx : anchor ρ W δ T v ≤ 4 := (target_bound hp hw hd h₀ _).trans
    (smooth_mass hd (neg_le_self h₀))
  have hc := costG_pos δ
  refine variance_bound (interior_entire hp hw.toField l.cont Q h₀ δ v)
    ⟨4*costG δ,by positivity,fun _ h₁ h₂ => k h₁ h₂ v⟩ hg hg' ht (add_nonneg hn (hg.trans hy))
      (by positivity : 0 ≤ 4*costG δ) (fun t => ⟨k (by simp) (by simp) v,k (by simp) (by simp) v⟩)
      a (by linarith only [hs,hn]) hd hd' (by linarith) hy ?_
  linarith

end ThermalSeparability.Columns
