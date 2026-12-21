import ThermalSeparability.Columns.Tracking

/-! Bound the unrotated comparison on a translated reset. This is
the only place that compares the two boundary vectors directly. -/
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

variable {η : ℝ}

omit [DecidableEq I] [Fintype I] in
theorem Within.smul (h : Within P F) (c : ℂ) : Within P (c • F) := by
  intro i
  obtain ⟨M,e⟩ := h i
  exact ⟨c • M,by rw [map_smul,e];rfl⟩

omit [DecidableEq I] in
theorem gap_scale (ρ : State X) (P : Powers.Site X) (F : I → Op X) (c : ℂ) :
    gap ρ P (c • F) = ‖c‖*gap ρ P F := by
  have h : amp ρ (c • F) = c • amp ρ F := by
    unfold amp
    exact (Matrix.smul_mul c (col F) _)
  have k : recovery ρ P (c • F) = c • recovery ρ P F := by
    ext i j : 1
    simp [recovery,rightAmp,col,extend,switched,localize]
  rw [gap,gap,h,k,←smul_sub,Analysis.hs_scale]

omit [DecidableEq I] in
theorem gap_cont (ρ : State X) (P : Powers.Site X) (hw : Field W) :
    Continuous (fun t => gap ρ P (W (axis t))^2) := by
  have c : Continuous fun t => W (axis t) := hw.cont.comp (by unfold axis;fun_prop)
  have a : Continuous fun t => amp ρ (W (axis t)) :=
    ((stack I X).continuous.comp c).matrix_mul continuous_const
  have b : Continuous fun t => localize P (W (axis t)) := (chooseMap I P).continuous.comp c
  have g : Continuous fun t => recovery ρ P (W (axis t)) := by
    have hs : Continuous fun t i => ρ.eval sqrt *
        P.inc (invRoot (P.red ρ) * localize P (W (axis t)) i * (P.red ρ).eval sqrt) := by
      apply continuous_pi;intro i
      exact continuous_const.mul (P.continuous_inc.comp
        ((continuous_const.mul ((continuous_apply i).comp b)).mul continuous_const))
    exact (stack I X).continuous.comp hs
  exact (hs_cont.comp (a.sub g)).pow 2

theorem follow (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (f : SupportedField P W) (k : FlowOn ρ P Q L T E)
    (hd : 0 < δ) (ht : δ ≤ T) (he : tolerance δ T E ≤ η) (he' : η ≤ 1)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (hi : |z.im| ≤ T/2) (v t : ℝ) :
    matHsNorm ((massG δ T:ℂ) • orbit ρ W v (-axis t) - amplitude ρ W δ T L v z)^2 ≤
      32*short ρ V W δ T v + 128*defect ρ V W v t + 2*η := by
  have ht' := hd.le.trans ht
  have hb := (approximation hp h f k hd ht' hl hr hi v).trans he
  rw [hs_flip] at hb
  have h₁ := pow_le_pow_left₀ (matHsNorm_nonneg _) hb 2
  have h₂ := tracking hp g h hd ht v t
  rw [hs_flip] at h₂
  apply (hs_split _ _ (target ρ W δ T v)).trans
  linarith only [h₁,h₂,pow_le_of_le_one (show 0 ≤ η from (matHsNorm_nonneg _).trans hb) he'
    (by decide : (2:ℕ) ≠ 0)]

theorem pointwise (hp : ρ.Faithful) (g : Balanced V) (h : Balanced W)
    (f : SupportedField P W) (pq : P.Before Q) (k : FlowOn ρ P Q L T E)
    (hd : 0 < δ) (ht : δ ≤ T) (he : tolerance δ T E ≤ η) (he' : η ≤ 1)
    (v t : ℝ) (hs : |t| ≤ T/2) :
    gap ρ Q (W (axis (v+t)))^2 ≤ 4096*(short ρ V W δ T v +
      defect ρ V W v t + η + Analysis.oscillation (interior ρ Q W δ T L v) t) := by
  let m := massG δ T
  let Y := W (axis (v+t))
  let J := smoothed W δ T L v
  have hm : 1/2 ≤ m := mass_floor hd ht
  have hm' : 0 ≤ m := by linarith
  have hw : Within Q Y := (f _).mono pq
  have hJ (z : ℂ) : Within Q (J z) := smoothed_local h.toField f pq k _ _ _
  have e := path_error hp (hw.smul (m:ℂ)) (hJ (-axis t)) (hJ (1/2-axis t)) t
  have hv : weigh ρ ((m:ℂ) • Y) (-axis t) = (m:ℂ) • orbit ρ W v (-axis t) := by
    change weighMap I ρ (-axis t) ((m:ℂ) • Y) = _
    rw [map_smul,orbit,show axis v - -axis t = axis (v+t) by simp [axis,add_mul]]
    rfl
  rw [hv,gap_scale,Complex.norm_real,norm_of_nonneg hm',hs_flip (weigh ρ (J _) _)] at e
  have hl := follow hp g h f k hd ht he he' (z:=-axis t) (by simp) (by simp)
    (by simpa using hs) v t
  have hr := follow hp g h f k hd ht he he' (z:=1/2-axis t) (by simp) (by simp)
    (by simpa using hs) v t
  change matHsNorm ((m:ℂ) • orbit ρ W v (-axis t) - weigh ρ (J (-axis t)) (-axis t))^2 ≤ _ at hl
  change matHsNorm ((m:ℂ) • orbit ρ W v (-axis t) - weigh ρ (J (1/2-axis t)) (1/2-axis t))^2 ≤ _ at hr
  have hq : 0 ≤ gap ρ Q Y := matHsNorm_nonneg _
  have htri {a b c x : ℝ} (h : m*x ≤ a+b+c) (hx : 0 ≤ x) :
      x^2 ≤ 12*(a^2+b^2+c^2) := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1/2*x)
      ((mul_le_mul_of_nonneg_right hm hx).trans h) 2
    nlinarith only [hs,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have r := htri e hq
  have ho : 0 ≤ Analysis.oscillation (interior ρ Q W δ T L v) t := sq_nonneg _
  have ea : axis (-t) = -axis t := by simp [axis]
  have eb : edge (-t) = 1/2-axis t := by simp [axis,edge,line];ring
  have hi := short_nonneg hp g h hd (hd.le.trans ht) v
  have hz := (defect_range hp g h v t).1
  have hn := (tolerance_nonneg hd (hd.le.trans ht) k.rate).trans he
  change gap ρ Q Y ^ 2 ≤ _
  unfold Analysis.oscillation interior at ho ⊢
  rw [ea,eb] at ho ⊢
  unfold J at hl hr r
  unfold m at hl hr r
  linarith only [hl,hr,r,ho,hi,hz,hn]

end ThermalSeparability.Columns
