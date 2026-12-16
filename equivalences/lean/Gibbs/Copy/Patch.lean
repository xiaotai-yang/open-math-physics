import Gibbs.Copy.Distance

/-! # A quantitative exterior comparison expressed only in terms of the filtered tests -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
open Double Recovery Regularization
namespace Copy

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {β : ℝ}
variable {d : ℕ} {Λ S : Region d} {Z L P : Op (Bits Λ)}
  {Q σ : State (Bits Λ)}
variable {R n : ℕ} {D : Interaction d} {J l α₀ η : ℝ} {H : Energy (Bits Λ)}

def amount (n : ℕ) (M δ α₀ ε η : ℝ) :=
  (16:ℝ)^n * (pairBound M δ α₀ ε + 2*ε) + 2*sqrt (2*sqrt ((2:ℝ)^n*η))

def Comparison (H : Energy (Bits Λ)) (Z : Op (Bits Λ)) (h : trace (Zᴴ*Z) = 1)
    (i : S ⊆ Λ) (W : ℝ) : Prop :=
  ∃ K : Energy (Bits Λ), Central S (K.mat-H.mat) ∧
    Within (part Z h (localOp i)) (canonical K.gibbs (localOp i)) W

theorem local_comparison (norm : trace (Zᴴ*Z) = 1)
    (f : Filters H Z S M δ α₀) (a : 0 ≤ M) (b : 0 ≤ δ) (w : 0 ≤ α₀)
    (i : S ⊆ Λ) (k : S.card ≤ n)
    (h : H.mat = total Λ D) (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (e : 0 < ε) (ek : ε ≤ 1)
    (l₀ : 1+ratio S ε ≤ exp l) (x : 0 < t) (y : t ≤ 1)
    (hp : 0 < η) (hc : defectCost d R n J l t (δ+sqrt ε*M) α₀ ≤ η) :
    Comparison H Z norm i (amount n M δ α₀ ε η) := by
  obtain ⟨σ,Q,K,m,z,g,_,v⟩ :=
    exterior norm f a b i k h r inc j e ek l₀ x y hp hc
  have p : 0 ≤ pairBound M δ α₀ ε := by
    have pp := Ordered.price_pos
    unfold pairBound
    positivity
  refine ⟨K,g,((distance m z p i).trans (canonical_distance v (localOp i))).relax ?_⟩
  unfold amount
  gcongr <;> norm_num

end Copy
end Gibbs
