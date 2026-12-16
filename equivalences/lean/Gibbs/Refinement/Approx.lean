import Gibbs.Refinement.Local
import Gibbs.Refinement.Exact

/-! # Uniform truncation at every construction scale -/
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

structure Cascade (D : Layout d) (Λ : Region d) (s : ℕ) (K : ℝ) (U : ℕ → Op (D.V Λ)) : Prop where
  start : 0 < s
  pos : 0 < K
  cap : K ≤ 1
  range : ∀ n, Range D (U n) (reach d (zoom d^n*s))
  step : ∀ n, ∃ V, Change D (Λ := Λ) (zoom d^n*s) (rate K n) V ∧ U (n+1) = U n * V

lemma embed_limit {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ → Op κ}
    {V : Op κ} (b : Tendsto g atTop (𝓝 V)) (e : Op κ →⋆ₐ[ℂ] Op μ) :
    Tendsto (fun n => e (g n)) atTop (𝓝 (e V)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at b ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [←map_sub]
    exact embed_norm _ _) b

lemma Cascade.cost (h : Cascade D Λ s K U)
    (j : Placed D f i A) (e : Small I a) (n : ℕ) :
    dist (act (f (U (n+1))) A) (act (f (U n)) A) ≤ localCost d a*‖A‖*rate K n ∧
    dist (back (f (U (n+1))) A) (back (f (U n)) A) ≤ localCost d a*‖A‖*rate K n := by
  obtain ⟨V,l,z⟩ := h.step n
  rw [z]
  exact correction (lt_of_lt_of_le h.start (lower d n s)) (rate_pos h.pos n).le
    (h.range n) l j e

theorem Cascade.error (h : Cascade D Λ s K U) (b : Tendsto U atTop (𝓝 W))
    (j : Placed D f i A) (e : Small I a) (n : ℕ) :
    dist (act (f W) A) (act (f (U n)) A) ≤ 2*(localCost d a*‖A‖)*rate K n ∧
    dist (back (f W) A) (back (f (U n)) A) ≤ 2*(localCost d a*‖A‖)*rate K n := by
  have t := embed_limit b f
  have k := h.cost j e
  have p : 0 ≤ localCost d a*‖A‖ := mul_nonneg (local_pos _ _).le (norm_nonneg _)
  exact ⟨limit_bound h.pos p (fun n => (k n).1) (act_limit t A) n,
    limit_bound h.pos p (fun n => (k n).2) (back_limit t A) n⟩

end Refinement
end Gibbs
