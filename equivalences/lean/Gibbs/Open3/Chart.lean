import Gibbs.Open3.Noncommutation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Analytic parameters for the field on the vertical paths -/
noncomputable section
open Real Metric Filter Matrix
open scoped Matrix.Norms.L2Operator Topology
namespace Gibbs.Open3
variable {d : ℕ} {E : Region d} {t m : ℝ} {z : ℂ} {S : Sample d}

/-- The parameter w is the change in log tanh of the field. -/
def strength (t : ℝ) (w : ℂ) : ℂ :=
  (Complex.log (1 + t * Complex.exp w) - Complex.log (1 - t * Complex.exp w)) / 2

lemma strength_diff (h : ‖(t : ℂ) * Complex.exp z‖ < 1) :
    DifferentiableAt ℂ (strength t) z := by
  have i := (Complex.abs_re_le_norm _).trans_lt h
  have a : 1 + (t : ℂ) * Complex.exp z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_lt.mp i).1]
  have b : 1 - (t : ℂ) * Complex.exp z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,Complex.one_re]
    linarith [(abs_lt.mp i).2]
  have v : DifferentiableAt ℂ (fun w : ℂ => t * Complex.exp w) z :=
    Complex.differentiableAt_exp.const_mul _
  exact (((v.const_add 1).clog a).sub ((v.const_sub 1).clog b)).div_const _

/-- Local holomorphy and a Lipschitz estimate at the real field. -/
lemma strength_control (a : 0 < t) (b : t < 1) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ w : ℂ, ‖w‖ < r →
      DifferentiableAt ℂ (strength t) w ∧ ‖strength t w - strength t 0‖ ≤ D * ‖w‖ := by
  have u : ‖(t : ℂ) * Complex.exp 0‖ < 1 := by
    rwa [Complex.exp_zero,mul_one,Complex.norm_real,Real.norm_of_nonneg a.le]
  have v : ∀ᶠ w : ℂ in 𝓝 0, ‖(t : ℂ) * Complex.exp w‖ < 1 :=
    (show ContinuousAt (fun w : ℂ => ‖(t : ℂ) * Complex.exp w‖) 0 by
      fun_prop).eventually (gt_mem_nhds u)
  obtain ⟨D,p,l⟩ := (strength_diff u).isBigO_sub.exists_pos
  obtain ⟨r,k,i⟩ := Metric.eventually_nhds_iff.mp (v.and l.bound)
  refine ⟨r,D,k,p,fun w j => ?_⟩
  obtain ⟨e,f⟩ := i (by simpa using j : dist w 0 < r)
  exact ⟨strength_diff e,by simpa only [sub_zero] using f⟩

structure Paths (d : ℕ) where
  edges : Region d
  paths : Region d
  layer : Region d
  paths_sub : paths ⊆ edges
  layer_sub : layer ⊆ edges
  disjoint : Disjoint layer paths

namespace Paths
variable (P : Paths d)

/-- Coefficients of the complex Z perturbation, with the sign for the
Hamiltonian convention used in the tables. -/
def change (t m : ℝ) (z b : ℂ) (x : Site d) :=
  if x ∈ P.layer then b else if x ∈ P.paths then -(strength t (z / m) - strength t 0) else 0

def W (t m : ℝ) (z b : ℂ) := field P.edges 2 (P.change t m z b)

def Z (S : Sample d) (t m : ℝ) (z b : ℂ) :=
  partition (S.energy.mat + total S.sites (P.W t m z b))

lemma W_range (S : Sample d) (t m : ℝ) (z b : ℂ) :
    RangeOn S.sites (P.W t m z b) 0 := field_range

lemma W_incident {δ : ℝ} {b : ℂ} (hb : ‖b‖ ≤ δ)
    (hp : ‖strength t (z / m) - strength t 0‖ ≤ δ) (Λ : Region d) :
    Incident Λ (P.W t m z b) δ := by
  have j := (norm_nonneg _).trans hb
  apply field_incident j
  intro x _
  unfold change
  split
  · exact hb
  split
  · rwa [norm_neg]
  simpa using j

lemma W_small (a : 0 < t) (b : t < 1) :
    ∃ N B : ℝ, 0 < N ∧ 0 < B ∧ ∀ m : ℝ, N ≤ m → ∀ z : ℂ, ‖z‖ < 5 →
      DifferentiableAt ℂ (strength t) (z / m) ∧
        ∀ v : ℝ, |v| ≤ 1/m → ∀ (P : Paths d) (Λ : Region d), Incident Λ (P.W t m z v) (B/m) := by
  obtain ⟨r,D,h,k,g⟩ := strength_control a b
  refine ⟨5/r,1+D*5,by positivity,by positivity,?_⟩
  intro m i z j
  have p : 0 < m := lt_of_lt_of_le (by positivity) i
  have e : ‖z / (m:ℂ)‖ = ‖z‖/m := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
  have w : ‖z / (m:ℂ)‖ < r := by
    rw [e,div_lt_iff₀ p]
    linarith [(div_le_iff₀ h).mp i]
  obtain ⟨l,u⟩ := g _ w
  refine ⟨l,fun v f P Λ => P.W_incident ?_ (u.trans ?_) Λ⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact f.trans (div_le_div_of_nonneg_right (by linarith) p.le)
  rw [e,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) p.le

end Paths
end Gibbs.Open3
