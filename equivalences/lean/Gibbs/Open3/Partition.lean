import Gibbs.Open3.Chart
import Gibbs.Open3.Obstruction

/-!
# From pressure estimates to an actual noncommuting partition-function zero

The partition function uses the matrix exponential, without factoring any
term through it. The normalizer can depend holomorphically on the path field.
-/
noncomputable section
open Real Metric Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d : ℕ} {E : Region d} {S : Sample d} {t m K L A C Γ : ℝ}
  {z b : ℂ} {P : Paths d} {Φ : ℂ → ℂ}

lemma partition_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℂ → Op ι} (v : DifferentiableAt ℂ D z) :
    DifferentiableAt ℂ (fun w => partition (D w)) z := by
  let tr : Op ι →L[ℂ] ℂ := (traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have a : AnalyticAt ℂ NormedSpace.exp (-D z) := NormedSpace.exp_analytic _
  exact tr.differentiableAt.comp z (a.differentiableAt.comp z v.neg)

lemma parameter_diff {c : ℂ → Site d → ℂ} (h : E ⊆ S.sites)
    (v : ∀ x ∈ E, DifferentiableAt ℂ (fun w => c w x) z) :
    DifferentiableAt ℂ (fun w => partition (S.energy.mat +
      total S.sites (field E 2 (c w)))) z := by
  apply partition_diff
  simp_rw [field_total h]
  apply DifferentiableAt.const_add
  apply DifferentiableAt.fun_sum
  exact fun i _ => (v _ i.property).smul (differentiableAt_const _)

lemma Paths.side_diff (h : P.edges ⊆ S.sites) (t m : ℝ) (z b : ℂ) :
    DifferentiableAt ℂ (P.Z S t m z) b := by
  apply parameter_diff (c := P.change t m z) h
  intro x _
  unfold change
  split_ifs <;> fun_prop

lemma Paths.path_diff (h : P.edges ⊆ S.sites)
    (v : DifferentiableAt ℂ (strength t) (z / m)) (b : ℂ) :
    DifferentiableAt ℂ (fun w => P.Z S t m w b) z := by
  apply parameter_diff (c := fun w => P.change t m w b) h
  intro x _
  have p : DifferentiableAt ℂ (fun w : ℂ => strength t (w / m)) z :=
    DifferentiableAt.fun_comp' (g := strength t) (f := fun w : ℂ => w / m) z v (by fun_prop)
  unfold change
  split_ifs
  · exact differentiableAt_const _
  · exact (p.sub_const _).neg
  exact differentiableAt_const _

def Paths.normalized (P : Paths d) (S : Sample d) (t m : ℝ) (Φ : ℂ → ℂ) (z b : ℂ) :=
  P.Z S t m z b / Φ z

/-- The finite-volume comparison estimates needed from the defect expansion.
No zero-freeness of the physical partition function is assumed. -/
structure Comparison (S : Sample d) (P : Paths d) (t m K L A C Γ : ℝ)
    (Φ : ℂ → ℂ) : Prop where
  transverse : Transverse S P.edges
  holo : DifferentiableOn ℂ Φ (Metric.ball 0 5)
  nonzero : ∀ z ∈ Metric.ball (0 : ℂ) 5, Φ z ≠ 0
  error_pos : 0 < L
  gain : 2*A ≤ Γ
  upper : ∀ b : ℂ, ‖b‖ ≤ 3*K → ‖P.normalized S t m Φ turn b‖ ≤ exp (Γ+L)
  flip : exp (Γ-L) ≤ ‖P.normalized S t m Φ turn K‖
  base : ∀ b : ℝ, |b| ≤ 1 → exp (-L) ≤ ‖P.normalized S t m Φ 0 b‖
  small : ∀ b : ℝ, |b| ≤ 1 → ∀ z ∈ Metric.ball (0 : ℂ) (1/2),
    ‖P.normalized S t m Φ z b‖ ≤ exp L
  large : ∀ b : ℝ, |b| ≤ 1 → ∀ z ∈ Metric.ball (0 : ℂ) 5,
    ‖P.normalized S t m Φ z b‖ ≤ exp (C*A)

lemma Comparison.pressure (g : Comparison S P t m K L A C Γ Φ)
    (v : ∀ z : ℂ, ‖z‖ < 5 → DifferentiableAt ℂ (strength t) (z / m)) :
    Pressure (P.normalized S t m Φ) m K L A C Γ := by
  refine ⟨g.error_pos,g.gain,fun b _ =>
    (Paths.side_diff g.transverse.1 t m turn b).div_const _,g.upper,g.flip,?_,
    g.base,g.small,g.large⟩
  intro b _ z i
  exact ((Paths.path_diff g.transverse.1 (v z (mem_ball_zero_iff.mp i)) b).differentiableWithinAt).div
    (g.holo z i) (g.nonzero z i)

theorem Comparison.zero (g : Comparison S P t m K L A C Γ Φ)
    (k : 1 ≤ K) (c : 1 ≤ C) (i : 1 ≤ m) (s : cost K C * m * L < A)
    (v : ∀ z : ℂ, ‖z‖ < 5 → DifferentiableAt ℂ (strength t) (z / m)) :
    ∃ (b : ℝ) (z : ℂ), |b| ≤ 1/m ∧ ‖z‖ < 5 ∧
      partition (S.energy.mat + total S.sites (P.W t m z b)) = 0 ∧
      ¬ Commute S.energy.mat (total S.sites (P.W t m z b)) := by
  obtain ⟨b,z,x,y,u⟩ := (g.pressure v).zero k c i s
  have n := g.nonzero z (mem_ball_zero_iff.mpr y)
  have e : P.Z S t m z b = 0 := (div_eq_zero_iff.mp u).resolve_right n
  exact ⟨b,z,x,y,e,g.transverse.at_zero (c := P.change t m z b) e⟩

end Gibbs.Open3
