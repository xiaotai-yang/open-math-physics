import Gibbs.Interior.Vacuum

/-! # Comparing a nearly local contraction with the vacuum -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}

lemma diff (ρ : State μ) (A B : Op μ) : wt ρ A - wt ρ B ≤ ‖A-B‖ := by
  rw [wt,wt,←Complex.sub_re,←State.mean_diff]
  exact (Complex.re_le_norm _).trans (ρ.mean_bound _)

lemma close_input (v : Vacuum D) (ω : State (D.V Λ)) (i : I ⊆ Λ)
    (h : mass v ω I ≤ (1/64)^2) {X Y : Op (D.V Λ)} (l : Local D i X)
    (p : ‖X-Y‖ ≤ 1/32) (k : ‖Y‖ ≤ 1) :
    wt ω Y ≤ wt (v.state Λ) Y + 1/4 := by
  have a := near_vacuum v ω i h l
  rw [sqrt_sq (by norm_num : (0:ℝ) ≤ 1/64)] at a
  have b := (Complex.re_le_norm _).trans a
  rw [Complex.sub_re] at b
  have t : wt ω X - wt (v.state Λ) X ≤ 4 * (1/64) * ‖X‖ := b
  have u := norm_sub_rev X Y
  have g := diff ω Y X
  have r := diff (v.state Λ) X Y
  linarith [norm_le_norm_sub_add X Y]

lemma lift_wt {X : Op (μ × ι)} (u : X ∈ unitary _) (ρ : State μ) (η : State ι)
    (A : Op μ) : wt (input X u ρ η) (lift X A) = wt ρ A :=
  lift_mean u ρ η A

end Gibbs.Interior
