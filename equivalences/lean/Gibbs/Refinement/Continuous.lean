import Gibbs.Refinement.Full

/-! # Continuity of unitary conjugation and expectations -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

open Filter Topology
variable {K : ℝ} {U : ℕ → Op (Block H × G.V H.sites)}

variable {μ : Type} [Fintype μ] [DecidableEq μ] {f : ℕ → Op μ} {V : Op μ}

omit [DecidableEq μ] in
lemma back_limit (p : Tendsto f atTop (𝓝 V)) (X : Op μ) :
    Tendsto (fun n => back (f n) X) atTop (𝓝 (back V X)) :=
  (p.star.mul tendsto_const_nhds).mul p

omit [DecidableEq μ] in
lemma act_limit (p : Tendsto f atTop (𝓝 V)) (X : Op μ) :
    Tendsto (fun n => act (f n) X) atTop (𝓝 (act V X)) :=
  (p.mul tendsto_const_nhds).mul p.star

lemma mean_limit (p : Tendsto f atTop (𝓝 V)) (ρ : State μ) :
    Tendsto (fun n => ρ.mean (f n)) atTop (𝓝 (ρ.mean V)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at p ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [←State.mean_diff]
    exact ρ.mean_bound _) p

lemma mean_exact (p : Tendsto f atTop (𝓝 V)) (ρ : State μ) (X : Op μ) {z : ℂ} {b : ℝ}
    (q : ∀ᶠ n in atTop, ‖ρ.mean (back (f n) X)-z‖ ≤ 4*rate K n*b) :
    ρ.mean (back V X) = z := by
  have a := ((mean_limit (back_limit p X) ρ).sub (tendsto_const_nhds (x := z))).norm
  have e : Tendsto (fun n => 4*rate K n*b) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((rate_zero K).const_mul 4).mul_const b
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto a e q) (norm_nonneg _)))

end Refinement
end Gibbs
