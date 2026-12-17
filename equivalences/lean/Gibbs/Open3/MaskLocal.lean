import Gibbs.Open3.Quantum

/-! # Local dependence and holomorphy of the same mask operators -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Gibbs.Marked Matrix
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d k : ℕ} {Λ X U : Region d} {D D' V : Interaction d}
  {J J' p : ℝ} {box : Region d → Region d}

lemma core_sum (Λ U : Region d) (D : Interaction d) :
    core Λ D U = ∑ X ∈ (supports Λ).filter (· ⊆ U), term Λ D X := by
  have l : eligible (Active Λ D) id U ⊆ (supports Λ).filter (· ⊆ U) :=
    fun _ i => mem_filter.mpr ⟨active_sub (mem_filter.mp i).1,(mem_filter.mp i).2⟩
  apply sum_subset l
  intro X i e
  obtain ⟨a,b⟩ := mem_filter.mp i
  have z : D X = 0 :=
    Classical.byContradiction fun n => e (mem_filter.mpr ⟨mem_filter.mpr ⟨a,n⟩,b⟩)
  rw [term_eq (mem_supports.mp a).2,z,map_zero]

lemma core_eq (h : ∀ X ∈ supports U, D X = D' X) (s : X ⊆ U) (Λ : Region d) :
    core Λ D X = core Λ D' X := by
  rw [core_sum,core_sum]
  refine sum_congr rfl fun A i => ?_
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨m,n⟩ := mem_supports.mp a
  rw [term_eq n,term_eq n,h _ (mem_supports.mpr ⟨m,b.trans s⟩)]

theorem masker_local (a : Background Λ D k J) (b : Background Λ D' k J')
    (g : Cover Λ k box) (V : Interaction d) (p : ℝ) (h : ∀ X ∈ supports U, D X = D' X) :
    masker Λ D V box p U = masker Λ D' V box p U := by
  unfold masker corrected Dilute.Z
  refine sum_congr rfl fun T i => ?_
  unfold pay part
  refine congrArg (_ • ·) (sum_congr rfl fun A _ => ?_)
  rw [a.local_change (g.boxes V),b.local_change (g.boxes V),
    core_eq h (show T \ A ⊆ U from sdiff_subset.trans (mem_powerset.mp i))]

lemma op_smul_diff {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℂ → Op ι} {z : ℂ}
    (h : DifferentiableAt ℂ H z) (r : ℝ) :
    DifferentiableAt ℂ (fun w => r • H w) z := by
  have h₀ : (fun w => r • H w) = fun w => (r:ℂ) • H w := funext fun w =>
    (Complex.coe_smul r (H w)).symm
  rw [h₀]
  exact h.const_smul (r:ℂ)

lemma relative_diff {ι : Type} [Fintype ι] [DecidableEq ι] {H : ℂ → Op ι} {z : ℂ}
    (h : DifferentiableAt ℂ H z) (M : Op ι) :
    DifferentiableAt ℂ (fun w => relative (H w) M) z := by
  have x : DifferentiableAt ℂ (fun w => time (1/2) (H w)) z :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z
      (op_smul_diff h (1/2))
  have y : DifferentiableAt ℂ (fun w => NormedSpace.exp (-(H w + M))) z :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (h.add_const M).neg
  exact (x.mul y).mul x

theorem masker_diff (D : ℂ → Interaction d) {z : ℂ}
    (h : DifferentiableAt ℂ (fun w => total Λ (D w)) z)
    (V : Interaction d) (box : Region d → Region d) (p : ℝ) (U : Region d) :
    DifferentiableAt ℂ (fun w => masker Λ (D w) V box p U) z := by
  unfold masker corrected Dilute.Z pay part
  apply DifferentiableAt.fun_sum
  intro T _
  refine op_smul_diff (H := fun w => part (function Λ (D w) V box) T) ?_ (correction p ^ T.card)
  unfold part
  apply DifferentiableAt.fun_sum
  intro A _
  exact op_smul_diff (relative_diff h (applied Λ V box (T \ A))) _

end Gibbs.Open3
