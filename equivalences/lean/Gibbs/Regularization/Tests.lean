import Gibbs.Regularization.Bound

/-! # Only one family of filtered Pauli tests is required -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
open Equilibrium
variable {d R n : ℕ} {Λ S : Region d} {D : Interaction d} {J α₀ : ℝ}
  {H : Energy (Bits Λ)} {Q σ : State (Bits Λ)} {Z P : Op (Bits Λ)}

def Filters (H : Energy (Bits Λ)) (Z : Op (Bits Λ)) (S : Region d) (M δ α₀ : ℝ) :=
  ∀ P, Product Λ S P → ∃ A, ‖A-P‖ ≤ α₀ ∧ Tested H Z A M δ ∧ Tested H Z Aᴴ M δ

def Copies (Z : Op (Bits Λ)) (σ Q : State (Bits Λ)) (S : Region d) (ε β : ℝ) :=
  ∀ P, Product Λ S P →
    matHsNorm (P * Q.eval sqrt - compress Z σ Q ε P * Q.eval sqrt) ≤ β

def pairBound (M δ α₀ ε : ℝ) := 6*price*(δ+sqrt ε*M) + 5*α₀

theorem Mix.copies (m : Mix Z σ Q ε) (a : 0 ≤ M) (b : 0 ≤ δ)
    (f : Filters H Z S M δ α₀) : Copies Z σ Q S ε (pairBound M δ α₀ ε) := by
  intro P p
  obtain ⟨A,v,g,w⟩ := f P p
  obtain ⟨i,j⟩ := m.both g w
  have u := comparison m.full (by positivity) i j (t := 0) (by norm_num) v m.bounded
  exact (le_add_of_nonneg_right (matHsNorm_nonneg _)).trans u

def ratio (S : Region d) (ε : ℝ) := 2*(4:ℝ)^S.card/ε

lemma patch_comm (i : S ⊆ Λ) (c : Central S σ.mat) (p : Product Λ S P) :
    Commute σ.mat P := by
  obtain ⟨A,rfl⟩ := Central.support p.letter.supp i
  exact c.commutes i A

theorem Mix.test (m : Mix Z σ Q ε) (a : 0 ≤ M) (b : 0 ≤ δ)
    (f : Filters H Z S M δ α₀) (i : S ⊆ Λ) (k : S.card ≤ n)
    (h : H.mat = total Λ D) (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (c : Central S σ.mat) (v : (((2*(4:ℝ)^S.card:ℝ):ℂ) • σ.mat-Z*Zᴴ).PosSemidef)
    (l₀ : 1+ratio S ε ≤ exp l) (x : 0 < t) (y : t ≤ 1) :
    ModularTest H Q S (defectCost d R n J l t (δ+sqrt ε*M) α₀) := by
  intro P p
  obtain ⟨A,z,g,w⟩ := f _ p
  obtain ⟨u₁,u₂⟩ := m.both g w
  have ce : 1 ≤ 2*(4:ℝ)^S.card :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have e := m.bound ce v (patch_comm i c p) p.letter.word.unitary
  have hc : 0 ≤ ratio S ε := div_nonneg (zero_le_one.trans ce) m.pos.le
  exact Ordered.test r inc j h i k p m.full hc e l₀ (by positivity) z m.bounded u₁ u₂ x y

end Regularization
end Gibbs
