import Gibbs.Contract.Price

/-! # A general rule for passing a polynomial moment through a local map -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}
variable {U V L M : Op (D.V Λ)} {f : Op (D.V Λ) → Op (D.V Λ)}


structure Spreads (D : Layout d) {Λ : Region d} (f : Op (D.V Λ) → Op (D.V Λ))
    (C c : ℝ) : Prop where
  norm : ∀ A, ‖f A‖ ≤ ‖A‖
  diff : ∀ A B, ‖f A-f B‖ ≤ ‖A-B‖
  near : ∀ {x : Site d} {m : ℕ} {A : Op (D.V Λ)},
    Local D (hood_sub : each Λ (2*m) x ⊆ Λ) A → ∀ n : ℕ, m+m ≤ n →
      ∃ Y, Local D (hood_sub : each Λ (2*n) x ⊆ Λ) Y ∧
        ‖Y-f A‖ ≤ Interchange.decay d (2*(2*m)) m C c * ‖A‖

lemma approx (v : Spreads D f C c) (h : Tiny D x p a U)
    (i : 1 ≤ m) (q : Interchange.decay d (2*(2*m)) m C c * (m:ℝ)^p ≤ 1)
    (l : m+m ≤ n) :
    ∃ Y, Local D (hood_sub : each Λ (2*n) x ⊆ Λ) Y ∧
      ‖Y-f U‖ * (m:ℝ)^p ≤ 3*a := by
  obtain ⟨A,g,b,k⟩ := Moment.approximate h i
  obtain ⟨Y,y,o⟩ := v.near g n l
  have t := (norm_sub_le_norm_sub_add_norm_sub _ (f A) (f U)).trans (add_le_add o (v.diff A U))
  refine ⟨Y,y,?_⟩
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (m:ℝ)^p)).trans
  rw [add_mul,mul_right_comm _ ‖A‖]
  have r := mul_le_mul_of_nonneg_right q (norm_nonneg A)
  linarith only [r,b,k]

end Gibbs.Contract
