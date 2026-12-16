import Gibbs.Interior.Counts

/-! # Iterating a fixed buffer estimate inside a larger region -/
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

lemma repeated {f : Region d → ℝ}
    (h : ∀ U, U ⊆ Λ → hood Λ U r ⊆ S → f U ≤ 1/2 * f (hood Λ U r) + a)
    (p : 0 ≤ a) (u : ∀ U ⊆ S, f U ≤ b) (j : I ⊆ Λ) (g : hood Λ I (n*r) ⊆ S) :
    f I ≤ (1/2:ℝ)^n * b + 2*a := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero,one_mul]
    exact (u I ((sub_hood j).trans g)).trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    rw [Nat.succ_mul] at g
    have z := h I j ((hood_mono (by omega)).trans g)
    have t := ih (I := hood Λ I r) hood_sub ((double_hood (by omega)).trans g)
    rw [pow_succ]
    linarith

end Gibbs.Interior
