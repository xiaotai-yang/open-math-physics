import Gibbs.Open3.Matching

/-! # Differentiation of the finite gas logarithm -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d}
  {S : Finset α} {g : Parameters d R L}
  {W : ℂ → Finset α → ℂ} {z : ℂ}

theorem Valid.diff (a : Valid loc g S (W z)) (h : Sparse loc S)
    (k : ∀ U ⊆ S, DifferentiableAt ℂ (fun w => W w U) z) :
    DifferentiableAt ℂ (fun w => pressure loc R S (W w)) z := by
  apply (a.safe h).diff_log (v := fun w => gas (grid loc R) (W w))
  intro T i
  by_cases p : Packed (grid loc R) T
  · simp only [gas_of _ p]
    exact k _ (flat_sub i)
  simp only [gas_off _ p]
  exact differentiableAt_const _

end Gibbs.Open3.Gas
