import Gibbs.Sandwich.Reference

/-! # Truncating both factors on a common ball -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}
variable {W₁ : Op (D.V Λ × G.V Λ)}


open Direct

lemma approx_mult {A B X Y : Op μ} (a : ‖A‖ ≤ 1) (y : ‖Y‖ ≤ 1)
    {ε δ : ℝ} (k : ‖X-A‖ ≤ ε) (t : ‖Y-B‖ ≤ δ) :
    ‖X * Y - A * B‖ ≤ ε+δ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A*Y) _).trans
  rw [←Matrix.sub_mul,←Matrix.mul_sub]
  exact add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) y).trans k))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans t))

lemma product_close {X Y : Op μ} (k : ‖X-Y‖ ≤ ε) (p : Projection P) :
    ‖X ⊗ₖ P - Y ⊗ₖ P‖ ≤ ε := by
  rw [←left_right,←left_right,←Matrix.sub_mul,←map_sub,left_right]
  exact (cut_norm _ p).trans k

lemma each_up (h : s ≤ r) (Λ : Region d) (x : Site d) :
    each Λ (s+s) x ⊆ each Λ (2*r) x := hood_mono (by omega)

lemma near_test (f : Direct.Frame w W ψ τ C c) (j : x ∈ Λ) (r : ℕ) :
    ∃ Z : Joint D G Λ,
      Local (D.pair (D.pair G)) (hood_sub : each Λ (2*r) x ⊆ Λ) Z ∧
      ‖Z-test w W x‖ ≤ Interchange.decay d 0 r C c := by
  obtain ⟨Y,k,v⟩ := near_gate f j r
  exact ⟨Y,k.up (each_up le_rfl _ _) hood_sub,v⟩

end Gibbs.Sandwich
