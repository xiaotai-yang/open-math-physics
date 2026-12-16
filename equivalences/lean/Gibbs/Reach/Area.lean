import Gibbs.Reach.Quotient

/-! # Spatial moments survive integration -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma integrate {U : ℝ → Op (G.V Λ)} {g : ℝ → ℝ} (i : Integrable U)
    (j : Integrable g) (l : 0 < a) (s : (∫ u, g u) ≤ a)
    (k : ∀ u, Tiny G x p (g u) (U u)) :
    Tiny G x p (2*a) (∫ u, U u) := by
  constructor
  · refine (norm_integral_le_of_norm_le j (ae_of_all _ fun u => (k u).1)).trans ?_
    linarith
  intro m h
  let S := LinearMap.range (G.incl (hood_sub : each Λ (2*m) x ⊆ Λ)).toLinearMap
  have w : 0 < (m:ℝ)^p := by positivity
  have o : (∫ u, g u / (m:ℝ)^p) ≤ a/(m:ℝ)^p := by
    rw [integral_div]
    exact div_le_div_of_nonneg_right s w.le
  obtain ⟨A,g₀,y⟩ := approximate_integral S i (j.div_const _) (div_pos l w) o
    (fun u => by
      obtain ⟨A,z,t⟩ := (k u).2 m h
      exact ⟨A,z,(le_div_iff₀ w).mpr t⟩)
  rw [←mul_div_assoc] at y
  exact ⟨A,g₀,(le_div_iff₀ w).mp y⟩


end Gibbs.Reach
