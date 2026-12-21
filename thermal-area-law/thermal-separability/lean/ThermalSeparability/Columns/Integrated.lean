import ThermalSeparability.Columns.Pointwise

/-! Integrated transport through the canonical isometry. The two real
times are averaged in their original coordinates. The resulting
estimate is on a single interval of reset angles. -/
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

variable {γ η h u E' : ℝ} {R : ℝ → Op X} {Z : Powers.Site X}

structure Precision (δ T E γ η : ℝ) : Prop where
  narrow : 0 < δ
  small : δ ≤ 1/2
  long : 1 ≤ T
  approx : tolerance δ T E ≤ η
  cap : η ≤ 1
  damp : 0 ≤ γ
  mild : γ ≤ 1/2
  loss : γ ≤ η
  cutoff : exp (-γ*exp T/4)*(4*costG δ) ≤ η

theorem Precision.nonneg (p : Precision δ T E γ η) : 0 ≤ η := p.damp.trans p.loss
theorem Precision.le (p : Precision δ T E γ η) : δ ≤ T := p.small.trans
  ((by norm_num : (1:ℝ)/2 ≤ 1).trans p.long)

def distance (ρ : State X) (Q : Powers.Site X) (W : ℂ → I → Op X) (v : ℝ) :=
  gap ρ Q (W (axis v))^2

theorem per_angle (hp : ρ.Faithful) (g : Balanced V) (a : Balanced W)
    (f : SupportedField P W) (pq : P.Before Q) (l : FlowOn ρ P Q L T E)
    (p : Precision δ T E γ η) (v : ℝ) :
    (∫ t in -(δ/2)..δ/2, distance ρ Q W (v+t)) ≤
      4096*((1+varCost)*η+3*δ*short ρ V W δ T v) := by
  let D := defect ρ V W v
  let U := interior ρ Q W δ T L v
  let b := short ρ V W δ T v
  have hd := p.narrow
  have ch : Continuous (distance ρ Q W) := gap_cont _ _ a.toField
  have cd : Continuous D := defect_time hp g.toField a.toField _
  have co : Continuous (Analysis.oscillation U) :=
    oscillation_cont (interior_entire hp a.toField l.cont Q (zero_le_one.trans p.long) δ v)
  have ct : Continuous fun t => distance ρ Q W (v+t) := ch.comp (continuous_const.add continuous_id)
  have c₂ : Continuous fun t => b+D t+η := (cd.const_add b).add continuous_const
  have c₃ : Continuous fun t => b+D t+η+Analysis.oscillation U t := c₂.add co
  have mk (t) (ht : t ∈ Set.Icc (-(δ/2)) (δ/2)) :
      distance ρ Q W (v+t) ≤ 4096*(b+D t+η+Analysis.oscillation U t) :=
    pointwise hp g a f pq l hd p.le p.approx p.cap _ _
      ((abs_le.mpr ht).trans (div_le_div_of_nonneg_right p.le (by norm_num)))
  have q := intervalIntegral.integral_mono_on (by linarith : -(δ/2) ≤ δ/2)
    (ct.intervalIntegrable _ _) ((c₃.const_mul 4096).intervalIntegrable _ _) (μ:=volume) mk
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (c₂.intervalIntegrable _ _) (co.intervalIntegrable _ _),
    intervalIntegral.integral_add ((cd.const_add b).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at q
  have b₁ : ∫ t in -(δ/2)..δ/2, D t ≤ 2*δ*b :=
    smooth_short cd (fun _ => (defect_range hp g a _ _).1) hd p.le
  have b₂ : ∫ t in -(δ/2)..δ/2, Analysis.oscillation U t ≤ varCost*η :=
    stable hp a f pq l hd p.small p.long p.approx p.cap p.damp p.mild p.loss p.cutoff v
  have k := mul_le_of_le_one_left p.nonneg (p.small.trans (by norm_num))
  change _ ≤ 4096*((1+varCost)*η+3*δ*b)
  linarith only [q,b₁,b₂,k]

theorem integrated (hp : ρ.Faithful) (g : Balanced V) (a : Balanced W)
    (fv : SupportedField Z V) (cov : Covariant ρ Z V) (f : SupportedField P W)
    (pz : P.Before Z) (r : FlowOn ρ P Z R u E') (pq : P.Before Q) (l : FlowOn ρ P Q L T E)
    (p : Precision δ T E γ η) (hu : 0 < u) (hu' : u ≤ 1/2)
    (hh : δ ≤ h) (hh' : h ≤ 1/2) :
    (∫ v in -(h/2)..h/2, distance ρ Q W v) ≤
      4096*((1+varCost)*η/δ+6*(4*average ρ V W 0+64*δ/u+6*E'*u)) := by
  have hd := p.narrow
  have hpos := hd.trans_le hh
  have b := short_bound (δ:=δ) hp g a fv cov f pz r hu hu' hd
    (hu'.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans p.long))
  have hb := (short_average hp g a hd (zero_le_one.trans p.long) hpos.le hh').trans
    (mul_le_mul_of_nonneg_left b (by norm_num))
  let D := distance ρ Q W
  let F := short ρ V W δ T
  have cF : Continuous F := short_cont hp g.toField a.toField _ _
  have cD : Continuous D := gap_cont _ _ a.toField
  have hf : Continuous (Function.uncurry fun v t => D (v+t)) :=
    cD.comp (continuous_fst.add continuous_snd)
  have c : Continuous fun v => 4096*((1+varCost)*η+3*δ*F v) :=
    ((cF.const_mul (3*δ)).const_add _).const_mul _
  have hv := intervalIntegral.integral_mono_on (neg_le_self hpos.le)
    ((interval_cont hf _ _).intervalIntegrable _ _) (c.intervalIntegrable _ _) (μ:=volume)
    (fun v _ => per_angle hp g a f pq l p v)
  have e := (averaged_subinterval cD (fun _ => sq_nonneg _) hpos hd hh).trans hv
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) ((cF.const_mul (3*δ)).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at e
  have ht := mul_le_of_le_one_left (show 0 ≤ (1+varCost)*η from
    mul_nonneg (add_nonneg zero_le_one varCost_pos.le) p.nonneg) (by linarith : h- -h ≤ 1)
  apply (mul_le_mul_iff_right₀ hd).mp
  conv_rhs => rw [mul_left_comm, mul_add δ, mul_div_cancel₀ _ hd.ne']
  unfold F D at *
  linarith only [e,ht,mul_le_mul_of_nonneg_left hb hd.le]

end ThermalSeparability.Columns
