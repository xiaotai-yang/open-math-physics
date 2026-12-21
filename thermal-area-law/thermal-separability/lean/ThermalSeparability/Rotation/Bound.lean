import ThermalSeparability.Rotation.Erase

/-! Average the four squared errors on the same interval of angles.
The total price of a set of n rotations is divided by n². -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

open MeasureTheory
variable {L : List (Powers.Site B)} {h K D : ℝ}

def reflectedCost (f : ℂ → ℂ) (t : ℝ) := cost f (-t)

theorem reflect_cont {f : ℂ → ℂ} {s : ℝ} (k : Analysis.Profile f s) :
    Continuous (reflectedCost f) := (cost_cont k.diff).comp continuous_neg

theorem reflect_int {f : ℂ → ℂ} {s : ℝ} (k : Analysis.Profile f s) (t : ℝ) (ht : 0 ≤ t) :
    ∫ v in -t..t, reflectedCost f v ≤ s := by
  unfold reflectedCost
  rw [intervalIntegral.integral_comp_neg,neg_neg]
  exact k.bound ht

theorem fraction_bounded (hp : ρ.Faithful) (hn : nested L) (hl : L ≠ [])
    (hk : ∀ R ∈ L, R.Before Q) {v : ℝ} (hv : |v| ≤ h) (hh : h ≤ 1) :
    (fraction ρ Q L v)^2 ≤ loss*h^2*reflectedCost (score ρ Q L) v :=
  (take_error hp hn hl hk v).trans
    ((profile hp hn hl hk).left_small (by rwa [abs_neg]) hh)

theorem average_price (hp : ρ.Faithful) (hn : nested L)
    (hk : Powers.Budget (L.map (bare A)) (ρ.eval log) K) (hK : 0 ≤ K) {v : ℝ} (hv : |v| ≤ h) :
    matHsNorm (drive ρ L v * ρ.eval sqrt-ρ.eval sqrt*drive ρ L v)^2 ≤
      16*K*(h/L.length)^2 := by
  apply (drive_error hp hn hk v).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sq_le_sq.mpr
  rw [abs_div,abs_div,abs_of_nonneg (show 0 ≤ h from (abs_nonneg _).trans hv)]
  exact div_le_div_of_nonneg_right hv (abs_nonneg _)

theorem bound (hp : ρ.Faithful) (pq : P.Before Q) (hn : nested L) (hl : L ≠ [])
    (hq : ∀ R ∈ L, R.Before Q)
    (hk : Powers.Budget (L.map (bare A)) (ρ.eval log) K) (hK : 0 ≤ K)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hd : ∫ v in -(h/2)..h/2, Columns.distance ρ (Q.add A) (reset ρ P) v ≤ D) :
    h*kms (ρ.relabel (Q.add A).split)^2 ≤
      64*(D + loss*h^2*((Typical.residue ρ P - Typical.residue ρ Q) + bill ρ Q L)
        + h*(16*K*(h/L.length)^2)) := by
  let x := Columns.distance ρ (Q.add A) (reset ρ P)
  let f := reflectedCost (score ρ Q [P])
  let g := reflectedCost (score ρ Q L)
  let M := loss*h^2
  let C := 16*K*(h/L.length)^2
  let y := kms (ρ.relabel (Q.add A).split)^2
  have he := local_profile hp pq
  have ha := profile hp hn hl hq
  have hM : 0 ≤ M := mul_nonneg Analysis.loss_pos.le (sq_nonneg _)
  have cx : Continuous x := gap_cont _ _ (reset_balanced hp _).toField
  have cf : Continuous f := reflect_cont he
  have cg : Continuous g := reflect_cont ha
  have cm : Continuous (fun v => M*(f v + g v)) := (cf.add cg).const_mul _
  have cs : Continuous (fun v => x v + M*(f v+g v)) := cx.add cm
  have cr : Continuous (fun v => 64*(x v + M*(f v+g v)+C)) :=
    ((cx.add cm).add continuous_const).const_mul _
  have hv (v : ℝ) (h' : v ∈ Set.Icc (-(h/2)) (h/2)) :
      y ≤ 64*(x v + M*(f v+g v)+C) := by
    have hu := (abs_le.mpr h').trans (by linarith : h/2 ≤ h)
    apply (erase_four hp pq hq v).trans
    rw [mul_add M,←add_assoc (x v)]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl
      (fraction_bounded hp (by simp [nested]) (by simp) (by simpa) hu hh'))
      (fraction_bounded hp hn hl hq hu hh')) (average_price hp hn hk hK hu)) (by norm_num)
  have t := intervalIntegral.integral_mono_on (by linarith : -(h/2) ≤ h/2)
    (continuous_const.intervalIntegrable _ _) (cr.intervalIntegrable _ _) (μ:=volume) hv
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_add
        (cx.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul,show h/2- -(h/2)=h by ring] at t
  exact t.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add (reflect_int he _ (by positivity))
      (reflect_int ha _ (by positivity))) hM)) le_rfl) (by norm_num))

end ThermalSeparability.Rotation
