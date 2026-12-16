import Gibbs.Turn.Rotate

/-! # Compare all local annihilating tests to the same energy -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}
  {χ : Site d → ℝ}
  {B₁ B₂ : Op (Block H)}
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}
open Rotation
variable {W : Op (Block H)} {e : W ∈ unitary _} {ξ : State (Block H)}
  {η : State (Block H × κ)} {Q : Op μ} {V : Op μ} {P₀ : State (μ × κ)}

abbrev level (d : ℕ) := step d + step d

def price (d : ℕ) (a u : ℝ) :=
  Nearest.factor (step d) * Nearest.factor (level d) * (a*u) * Weight.budget d ^ 2

lemma price_nn (d : ℕ) (l : 0 ≤ a) (k : 0 ≤ u) : 0 ≤ price d a u :=
  mul_nonneg (mul_nonneg (mul_nonneg (Nearest.factor_pos _).le (Nearest.factor_pos _).le)
    (mul_nonneg l k)) (sq_nonneg _)

theorem test (c : Expense.Controls H L s C v)
    (l : Contract.Good d (level d) C v u) (m : 0 ≤ a) (k : 0 ≤ u)
    (τ : ∀ i, Tiny (Layout.data d) (i:H.sites).val (level d) a (V₀ i))
    (j : ∀ i, (V₀ i).IsHermitian) (o : ∀ i, V₀ i * (reference H).mat = 0)
    (ξ : State (Block H)) :
    wt ξ (Grow.meter V₀) ≤ price d a u * wt ξ (Grow.meter L) := by
  obtain ⟨U,T,t,e⟩ := c.prepared
  rw [Grow.additivity,Grow.read t e ξ]
  refine (Finset.sum_le_sum (fun i _ ↦
    Grow.point t l (τ i) (j i) (o i) ξ)).trans ?_
  rw [← Finset.mul_sum,price,mul_assoc _ (Weight.budget d ^ 2)]
  exact mul_le_mul_of_nonneg_left (Smear.sum_avg _ _ (le_refl (step d)))
    (mul_nonneg (mul_nonneg (Nearest.factor_pos _).le (Nearest.factor_pos _).le)
      (mul_nonneg m k))


end Gibbs.Turn
