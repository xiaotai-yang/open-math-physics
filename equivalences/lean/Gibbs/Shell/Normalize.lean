import Gibbs.Shell.Increments

/-! # Represent one term by its normalized shells -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

def Supported (D₀ : Layout d) (x : Site d) (P : ℕ → Op (D₀.V Λ)) :=
  ∀ n : ℕ, (P n).IsHermitian ∧
    Local D₀ (hood_sub : each Λ n x ⊆ Λ) (P n)

lemma increments {P : ℕ → Op (D₀.V Λ)} (k : Supported D₀ x P) :
    Supported D₀ x (inc P) := by
  intro n
  cases n with
  | zero => exact k 0
  | succ n =>
    exact ⟨(k (n+1)).1.sub (k n).1,
      difference (k (n+1)).2 ((k n).2.up (hood_mono (Nat.le_succ n)) hood_sub)⟩

lemma normalize (p : 0 < C) (P : ℕ → Op (D₀.V Λ)) (k : Supported D₀ x P)
    (e : ∀ n : ℕ, ‖P n‖ ≤ C * exp (-a*n)) :
    ∃ Q : ℕ → Op (D₀.V Λ), Supported D₀ x Q ∧ (∀ n : ℕ, ‖Q n‖ ≤ exp (-a*n)) ∧
      ∀ n, (C:ℂ) • Q n = P n := by
  refine ⟨fun n => ((C:ℂ)⁻¹) • P n,fun n =>
    ⟨(k n).1.smul (by change star ((C:ℂ)⁻¹) = _; simp),scale (k n).2 _⟩,?_,?_⟩
  · intro n
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact (inv_mul_le_iff₀ p).mpr (e _)
  intro n
  exact smul_inv_smul₀ (by exact_mod_cast p.ne' : (C:ℂ) ≠ 0) _

end Gibbs.Shell
