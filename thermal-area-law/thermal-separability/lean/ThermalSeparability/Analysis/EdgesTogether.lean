import ThermalSeparability.Analysis.Variance

/-! Recover the two edges at the same imaginary coordinate. The
reflections t and -t must be paired before integrating. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

open Matrix CkgGap JointAreaLaws
open scoped Matrix.Norms.L2Operator

variable {A C : Type} [Fintype A] [Fintype C] {H : ℂ → Matrix A C ℂ}
  {γ T R B δ η : ℝ}

def oscillation (H : ℂ → Matrix A C ℂ) (t : ℝ) :=
  matHsNorm (H (axis (-t))-H (edge (-t)))^2

theorem oscillation_cont (d : Entire H) : Continuous (oscillation H) := by
  have c : Continuous H := continuous_matrix fun i j => (d i j).continuous
  exact (hs_cont.comp ((c.comp (by unfold axis;fun_prop : Continuous fun t => axis (-t))).sub
    (c.comp (by unfold edge line;fun_prop : Continuous fun t => edge (-t))))).pow 2

theorem variance_bound (d : Entire H)
    (b : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → matHsNorm (H z) ≤ K)
    (hg : 0 ≤ γ) (hs : γ ≤ 1/2) (ht : 1 ≤ T) (hr : 0 ≤ R) (hb : 0 ≤ B)
    (g : ∀ t, matHsNorm (H (axis t)) ≤ B ∧ matHsNorm (H (edge t)) ≤ B)
    (h : ∀ t, |t| ≤ T/2 → matHsNorm (H (axis t)) ≤ R ∧ matHsNorm (H (edge t)) ≤ R)
    (high : exp (-γ*exp T/4)*B ≤ R)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hr' : R ≤ 5) (hk : γ ≤ η)
    (hm : R - matHsNorm (H (1/4)) ≤ 2*η) :
    ∫ t in -(δ/2)..(δ/2), oscillation H t ≤ varCost*η := by
  obtain ⟨Z,hZ,eZ⟩ := dual_vector (H (1/4))
  let f := fun z => matInner Z (H z)
  have test (z : ℂ) : ‖f z‖ ≤ matHsNorm (H z) :=
    (inner_bound _ _).trans (mul_le_of_le_one_left (matHsNorm_nonneg _) hZ)
  obtain ⟨K,hK,hk'⟩ := b
  have p : Peak f γ T R B :=
    ⟨((Entire.const Zᴴ).mul d).trace,⟨_,hK,fun z a b => (test z).trans (hk' z a b)⟩,hg,hs,ht,hr,hb,
      fun t => ⟨(test _).trans (g _).1,(test _).trans (g _).2⟩,
      fun t e => ⟨(test _).trans (h _ e).1,(test _).trans (h _ e).2⟩,high⟩
  have u := p.integrate hd hd' hr' hk (by unfold f;rw [eZ];exact hm)
  have cb := low_cont p.diff R
  have cm : Continuous (fun t => low f R (-t)) := cb.comp continuous_neg
  have cc : Continuous (fun t => 20*(low f R t + low f R (-t))) :=
    (cb.add cm).const_mul _
  have m : -(δ/2) ≤ δ/2 := by linarith
  have y (t : ℝ) (ht' : t ∈ Icc (-(δ/2)) (δ/2)) :
      oscillation H t ≤ 20*(low f R t + low f R (-t)) := by
    have e : |t| ≤ T/2 := (abs_le.mpr ht').trans (by linarith)
    have a := h (-t) (by rwa [abs_neg])
    have l := pair_variance hZ a.1 a.2 hr'
    have k := (Complex.re_le_norm _).trans ((test _).trans (h t e).1)
    have j := (Complex.re_le_norm _).trans ((test _).trans (h t e).2)
    unfold oscillation low
    simp only [neg_neg]
    unfold f at *
    linarith only [l,k,j]
  have e := intervalIntegral.integral_mono_on m ((oscillation_cont d).intervalIntegrable _ _)
    (cc.intervalIntegrable _ _) (μ:=volume) y
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (cb.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg,neg_neg] at e
  unfold varCost
  linarith only [e,u]

end ThermalSeparability.Analysis
