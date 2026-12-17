import Magnets.Four.Correlation

/-! # A uniform two-spin bound, including coincident positions -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
variable {a : Aligned D R J E j s} {i l : Λ} {b δ : ℝ}

open Complex.HadamardThreeLines

lemma strip_unit {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (H : Energy κ)
    {X Y : Op κ} (h : ‖X‖ ≤ 1) (k : ‖Y‖ ≤ 1) (w : t ∈ Set.Icc (0:ℝ) 1) :
    ‖H.gibbs.mean (H.slide t X * Y)‖ ≤ 1 := by
  let F := fun z => H.gibbs.mean (H.move z X * Y)
  have d : Differentiable ℂ F :=
    H.gibbs.meanMap.differentiable.comp ((H.move_diff X).mul_const Y)
  have m : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨H.moveCost X*‖Y‖,?_⟩
    rintro _ ⟨z,u,rfl⟩
    have v : z.re ∈ Set.Icc (0:ℝ) 1 := u
    exact (H.gibbs.mean_bound _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (H.move_bound (abs_le.mpr ⟨by linarith [v.1],v.2⟩) X)
        (norm_nonneg _)))
  have e (z : ℂ) (u : z.re = 0 ∨ z.re = 1) : ‖F z‖ ≤ 1 := by
    have l := (H.rotate_norm z.im X).trans h
    unfold F
    have q := Complex.re_add_im z
    rcases u with u|u
    · rw [u,Complex.ofReal_zero,zero_add] at q
      rw [← q,Energy.move_imag]
      exact (H.gibbs.mean_bound _).trans ((norm_mul_le _ _).trans
        (mul_le_one₀ l (norm_nonneg _) k))
    rw [u] at q
    rw [← q,Energy.move_formula,thermal_cycle]
    exact (H.gibbs.mean_bound _).trans ((norm_mul_le _ _).trans
      (mul_le_one₀ k (norm_nonneg _) l))
  have b := norm_le_interp_of_mem_verticalClosedStrip₀₁' F
    (show (t:ℂ) ∈ verticalClosedStrip 0 1 from w) d.diffContOnCl m
    (fun z q => e z (.inl q)) (fun z q => e z (.inr q))
  simpa [F,Energy.move_at] using b

lemma Aligned.corr_unit (a : Aligned D R J E j s) (x y : Λ) (w : t ∈ Set.Icc (0:ℝ) 1) :
    |corr D s x y t| ≤ 1 :=
  (a.corr_le x y t).trans (strip_unit D (onsite_norm _ _).le (onsite_norm _ _).le w)

end Magnets.Lee
