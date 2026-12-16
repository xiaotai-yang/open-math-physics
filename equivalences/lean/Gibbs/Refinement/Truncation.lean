import Gibbs.Refinement.Approx
import Gibbs.Refinement.Between

/-! # Approximation of both conjugations, uniformly in the spectator -/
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
variable {K : ℝ} {U : ℕ → Op (D.V Λ)} {W : Op (D.V Λ)}
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {A : Op μ} {i : I ⊆ Λ}

/-- The same unitary works simultaneously for all observables and all spectator dimensions. -/
def Truncates (D : Layout d) {Λ : Region d} (W V : Op (D.V Λ)) (δ : ℝ) : Prop :=
  ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    {I : Region d} {i : I ⊆ Λ} {A : Op μ} {a : ℕ}, Placed D f i A → Small I a →
      dist (act (f W) A) (act (f V) A) ≤ δ * (1+(a:ℝ))^d * ‖A‖ ∧
      dist (back (f W) A) (back (f V) A) ≤ δ * (1+(a:ℝ))^d * ‖A‖

def QuasiLocal (D : Layout d) {Λ : Region d} (W : Op (D.V Λ)) (C c : ℝ) :=
  ∀ r : ℕ, ∃ V, Range D (Λ := Λ) V r ∧
    Truncates D W V (C * exp (-c*(r:ℝ)^power d))

lemma small_radius (u : W ∈ unitary _) (e : 2 ≤ δ) : Truncates D (Λ := Λ) W 1 δ := by
  intro μ _ _ f I i A a j k
  have b : 2 ≤ δ * (1+(a:ℝ))^d :=
    e.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp)))
  have y : ‖act (f W) A - A‖ ≤ δ * (1+(a:ℝ))^d * ‖A‖ := by
    apply (norm_sub_le _ _).trans
    rw [Rotation.act_norm (map_unitary f u),←two_mul]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _)
  rw [map_one,Rotation.act_one,back_one,dist_eq_norm,dist_eq_norm,back_change (map_unitary f u)]
  exact ⟨y,y⟩

lemma whole_cost (d a : ℕ) (e : 2 * localCost d 0 * η ≤ δ)
    (h : 0 ≤ η) (x : ℝ) (p : 0 ≤ x) :
    2*(localCost d a * x)*η ≤ δ*(1+(a:ℝ))^d*x := by
  calc
    _ ≤ 2*(localCost d 0 * (1+(a:ℝ))^d * x)*η := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (local_poly d a) p) zero_le_two) h
    _ = 2*localCost d 0*η * (1+(a:ℝ))^d*x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity)) p

lemma Cascade.truncates (h : Cascade D Λ s K U) (b : Tendsto U atTop (𝓝 W))
    (e : 2 * localCost d 0 * rate K n ≤ δ) : Truncates D (Λ := Λ) W (U n) δ := by
  intro μ _ _ f I i A a j k
  have g := h.error b j k n
  have t := whole_cost d a e (rate_pos h.pos n).le _ (norm_nonneg A)
  exact ⟨g.1.trans t,g.2.trans t⟩

end Refinement
end Gibbs
