import Gibbs.Twins.Amplitudes

/-! # Gradient remainder controlled by the two orbit bounds -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}
variable {v : ι → ℝ} {X₁ : ι → Op μ} {X₂ : ι → Op κ} {Z₁ : ι → Matrix μ κ ℂ}

theorem estimate (p : (Y*Yᴴ).PosDef) (k : 0 ≤ a)
    (h : Bound v (fun j => error (X₁ j) (X₂ j) (v j) Y) a)
    (g : Bound v (fun j => error (X₂ j) (X₁ j) (v j) Yᴴ) a) :
    matHsNorm (∑ j, extra (X₁ j) (X₂ j) (v j) Y) ≤ Multiplier.constant*a := by
  obtain ⟨L,R,m⟩ := matching p
  let x := fun i : μ × κ => log (L.E i.1)-log (R.E i.2)
  have l := (h.map (observe L R) (fun Z => (norm L R Z).le)).wide
  have r := (g.map (reverse L R Y) (contraction m.row m.col)).wide
  rw [←norm L R,←flat_norm]
  apply le_trans _ (Multiplier.estimate k l r x)
  apply cart_mono
  rintro ⟨i,j⟩
  change ‖observe L R _ i j‖ ≤ _
  rw [map_sum,Matrix.sum_apply]
  change ‖∑ z, Levels.read L R (extra (X₁ z) (X₂ z) (v z) Y) i j‖ ≤ _
  simp_rw [m.modes]
  by_cases n : R.E j = 0
  · simp only [n,if_true,sum_const_zero,norm_zero,norm_nonneg]
  simp only [if_neg n]
  exact le_rfl

end Gibbs.Twins
