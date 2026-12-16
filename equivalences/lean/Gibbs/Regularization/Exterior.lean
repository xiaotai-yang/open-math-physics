import Gibbs.Regularization.Tests

/-! # A single exterior change and a simultaneous estimate for all copies -/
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

open Double

theorem exterior {η : ℝ} (norm : trace (Zᴴ*Z) = 1)
    (f : Filters H Z S M δ α₀) (a : 0 ≤ M) (b : 0 ≤ δ)
    (i : S ⊆ Λ) (k : S.card ≤ n)
    (h : H.mat = total Λ D) (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (e : 0 < ε) (ek : ε ≤ 1)
    (l₀ : 1+ratio S ε ≤ exp l) (x : 0 < t) (y : t ≤ 1)
    (hp : 0 < η) (hc : defectCost d R n J l t (δ+sqrt ε*M) α₀ ≤ η) :
    ∃ (σ Q : State (Bits Λ)) (K : Energy (Bits Λ)),
      Mix Z σ Q ε ∧ Copies Z σ Q S ε (pairBound M δ α₀ ε) ∧
      Central S (K.mat-H.mat) ∧
      Q.entropy K.gibbs + K.gibbs.entropy Q ≤ 2*((2:ℝ)^S.card*η) ∧
      Within Q K.gibbs (2*sqrt ((2:ℝ)^S.card*η)) := by
  obtain ⟨σ,u,c,v⟩ := reference norm i
  obtain ⟨Q,m⟩ := mix norm u e ek
  have test : ModularTest H Q S η := fun P p =>
    (m.test a b f i k h r inc j c v l₀ x y P p).trans hc
  obtain ⟨K,z,w,g⟩ := test.correct i m.full hp
  exact ⟨σ,Q,K,m,m.copies a b f,z,w,g⟩

end Regularization
end Gibbs
