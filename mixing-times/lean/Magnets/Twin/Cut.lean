import Magnets.Twin.Bond
import Magnets.Width.Cut

/-! # Summing the translated perturbation only over crossing bonds -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open Gibbs.Exchange
variable {E : Finset (Edge d)} {e : Edge d} {w : Coupling d} {h : ℝ}

lemma field_strain (D : Energy (Bits Λ)) (W : Region d) (s h : ℝ) :
    strain D W s (total Λ (field Λ h)) = 0 := by
  rw [field,Assembly.retain _ _ (fun i : Λ => singleton_subset_iff.mpr i.property)
    (fun i => singleton_nonempty _),map_sum]
  refine sum_eq_zero fun i _ => inactive _ ?_ _ _ _
  simp only [singleton_subset_iff,disjoint_singleton_left]
  exact Classical.em _

lemma exchange_strain (r : Internal Λ E) (c : ∀ e ∈ E, ∀ a, |w e a| ≤ J)
    (u : ∀ i, SmallSlide H s (onsite Λ i)) (W : Region d) :
    ‖strain H W s (total Λ (exchange E w))‖ ≤ (cuts E W).card * (48*J) := by
  rw [exchange,Assembly.retain _ _ (fun i : E => r i i.property)
    (fun _ => ends_nonempty _),map_sum,←cut_count]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases k : Cut W i.val
  · rw [if_pos k]
    exact pair_strain _ (c _ i.property) u _
  rw [if_neg k,inactive _ (not_cut k),norm_zero]

lemma sw_bound (r : Internal Λ E) (c : ∀ e ∈ E, ∀ a, |w e a| ≤ J)
    (l : H.mat = total Λ (exchange E w + field Λ h)) (p : |s| ≤ 1)
    (u : ∀ t, |t| ≤ |s| → ∀ i, SmallSlide H t (onsite Λ i)) (W : Region d) :
    ‖(H.pair H).slide s (sw Λ W)‖ ≤ exp ((cuts E W).card * (48*J)) := by
  apply growth (sw_norm _ _).le (sw_deriv H W) p
  intro t k
  change ‖strain H W t H.mat‖ ≤ _
  rw [l,total_add,map_add,field_strain,add_zero]
  exact exchange_strain r c (u t k) W

lemma safe_scan (r : Internal Λ E) (c : ∀ e ∈ E, ∀ a, |w e a| ≤ J) (j : 0 ≤ J)
    (l : H.mat = total Λ (exchange E w + field Λ h))
    (a : Width Λ E b) (p : |s| ≤ 1) (k : b*(48*J) ≤ x)
    (u : ∀ t, |t| ≤ |s| → ∀ i, SmallSlide H t (onsite Λ i)) :
    Scan (Safe H s x) Λ := by
  refine Scan.mono a fun W _ m => ?_
  have g : exp ((cuts E W).card*(48*J)) ≤ exp x :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_right m (by positivity)).trans k)
  exact ⟨(sw_bound r c l p u W).trans g,(sw_bound (s := -s) r c l
    (by rw [abs_neg]; exact p) (by rw [abs_neg]; exact u) W).trans g⟩

end Magnets.Twin
