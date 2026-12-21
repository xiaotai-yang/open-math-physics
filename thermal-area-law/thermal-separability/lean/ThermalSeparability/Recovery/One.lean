import ThermalSeparability.Recovery.OneStep

/-! A single emitting memory and a reference of bounded information.
The same measurement can be credited to every receiver. -/
noncomputable section
namespace ThermalSeparability.Recovery
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Receivers Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R B Y : Type} [Fintype R] [Fintype B] [Fintype Y]
  [DecidableEq R] [DecidableEq B] [DecidableEq Y]

structure Emission (ρ : State (R × B)) (ν : State (R × Y)) (ε : ℝ) where
  V : Matrix (B × Y) B ℂ
  iso : Vᴴ * V = 1
  memory : dist₁ ρ (pairLeft (via ρ (lift_isometry R iso))) ≤ ε
  output : dist₁ ν (pairRight (via ρ (lift_isometry R iso))) ≤ ε

variable {ρ : State (R × B)} {ν : State (R × Y)} {ε : ℝ}

theorem accumulate (e : Emission ρ ν ε) (M : Op (R × Y)) (hm : Admissible M)
    {q h : ℝ} (hq : 0 ≤ q) (hh : productBound M h) (n : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (τ : State ((R × W) × B))
      (f : Panel R W), Family R (Fintype.card Y) n f ∧
      mutualInfo (ungroup τ) = mutualInfo ρ ∧ dist₁ ρ (rimState τ) ≤ n*ε ∧
      n*(2*q*((ν.mean M).re - n*ε - h)-q^2) ≤ f (left τ).mat := by
  have he : 0 ≤ ε := (dist₁.nonneg _ _).trans e.memory
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,withUnit ρ,0,Family.idle,
      unit_info ρ,?_,by simp⟩
    rw [dist₁,unit_rim,sub_self,(trNorm_eq_zero_iff _).mpr rfl]
    simp
  | succ n ih =>
    obtain ⟨W,fw,dw,τ,f,hf,ht,hρ,h₁⟩ := ih
    let T := grow τ e.iso
    have hw := dist₁.via_le ρ (rimState τ) (lift_isometry R e.iso)
    have h₂ : dist₁ ν (pairRight (left T)) ≤ (↑n+1)*ε := by
      rw [dist₁,show T = grow τ e.iso from rfl,grow_new]
      exact (dist₁.triangle ν _ _).trans ((add_le_add e.output
        ((dist₁.pairRight_le _ _).trans (hw.trans hρ))).trans_eq (by ring))
    refine ⟨W × Y,inferInstance,inferInstance,T,_,
      Family.join (Equiv.refl (W × Y)) hf (Family.leaf M q h le_rfl hm hh hq),
      (grow_total τ e.iso).trans ht,?_,?_⟩
    · rw [dist₁,show T = grow τ e.iso from rfl,grow_memory,Nat.cast_succ]
      exact (dist₁.triangle ρ _ _).trans ((add_le_add e.memory
        ((dist₁.pairLeft_le _ _).trans (hw.trans hρ))).trans_eq (by ring))
    · rw [plus_pair,show T = grow τ e.iso from rfl,grow_old,mark_value,Nat.cast_succ]
      have hx := (dist₁.mean ν (pairRight (left T)) hm.2.1).trans h₂
      change _ ≤ f (left τ).mat + (2*q*(((pairRight (left T)).mean M).re-h)-q^2)
      linarith only [h₁,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*q),
        show 0 ≤ (n:ℝ)*q*ε by positivity]

theorem one_reference (e : Emission ρ ν ε) (n : ℕ) (hn : 0 < n) :
    PPTApprox ν (n*ε + √(80*mutualInfo ρ/n)) := by
  apply upper_from_products
  intro M hm h hh
  have he := mutual_nonneg ρ
  have hn' : 0 < (n:ℝ) := by positivity
  let q := (ν.mean M).re - (n:ℝ)*ε - h
  rcases le_or_gt q 0 with hq|hq
  · unfold q at hq
    linarith [sqrt_nonneg (80*mutualInfo ρ/n)]
  obtain ⟨W,fw,dw,τ,f,hf,ht,_,ha⟩ := accumulate e M hm hq.le hh n
  have hh' := monogamy hf (left τ)
  have hmi : mutualInfo (left τ) ≤ mutualInfo ρ := by
    rw [← ht,(mi_chain τ).1]
    exact le_add_of_nonneg_right (conditional_all _)
  change (n:ℝ)*(2*q*q-q^2) ≤ _ at ha
  have hw : q^2 ≤ 80*mutualInfo ρ/n := by
    rw [le_div_iff₀ hn']
    linarith only [ha,hh',hmi]
  have ht' := le_sqrt_of_sq_le hw
  unfold q at ht'
  linarith

theorem wide_emission (τ : State ((R × B) × Y)) :
    Nonempty (Emission (left τ) (pairRight (wide τ)) (2*√(kms τ))) := by
  obtain ⟨V,hv,h⟩ := memory_recovery τ
  exact ⟨⟨V,hv,by
    have e := (dist₁.pairLeft_le _ _).trans h
    rwa [dist₁,wide_old] at e, (dist₁.pairRight_le _ _).trans h⟩⟩

theorem wide_ppt (τ : State ((R × B) × Y)) (n : ℕ) (hn : 0 < n) :
    PPTApprox (pairRight (wide τ))
      (n*(2*√(kms τ)) + √(80*mutualInfo (left τ)/n)) := by
  obtain ⟨e⟩ := wide_emission τ
  exact one_reference e n hn

end ThermalSeparability.Recovery
