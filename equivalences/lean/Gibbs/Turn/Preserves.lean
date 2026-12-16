import Gibbs.Turn.Cost

/-! # Bound the cost of a localized unitary preserving the reference -/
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

structure Preserves (H : Sample d) {W : Op (Block H)} (e : W ∈ unitary _) (p : ℕ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  fixed : Triple.turn e (reference H).mat = (reference H).mat
  pull : ∀ {x : Site d} {a : ℝ} {Q : Op (Block H)}, Tiny (Layout.data d) x p a Q →
    Tiny (Layout.data d) x p (a*r) (Triple.pull e Q)

lemma zero (h : Triple.turn e (reference H).mat = (reference H).mat)
    (v : A * (reference H).mat = 0) : Triple.pull e A * (reference H).mat = 0 := by
  rw [←Triple.pull_turn e (reference H).mat,h,←map_mul,v,map_zero]

lemma evolution (l : Preserves H e (level d) r)
    (c : Expense.Controls H L s C v)
    (m : Contract.Good d (level d) C v u) (a₀ : 0 ≤ a) (k : 0 ≤ u)
    (j : ∀ i, Tiny (Layout.data d) (i:H.sites).val (level d) a (L i))
    (R : State (Block H × κ)) :
    Grow.energy L (rotate e R) ≤ price d (a*r) u * Grow.energy L R := by
  obtain ⟨U,T,t,b⟩ := c.prepared
  have h : Triple.pull e (Grow.meter L) = Grow.meter (fun i ↦ Triple.pull e (L i)) := by
    rw [Grow.meter,Grow.meter,map_sum]
  rw [read_energy,h]
  have y := test (V₀:=fun i ↦ Triple.pull e (L i)) c m (mul_nonneg a₀ l.nonneg) k
    (fun i ↦ l.pull (j i)) (fun i ↦ Skew.herm (t.read (b i)).1.isHermitian _)
    (fun i ↦ zero l.fixed (Grow.kernel t (b i))) (R.onAlgebra (leftOp (Block H) κ))
  rw [wt,wt,State.onAlgebra_mean,State.onAlgebra_mean] at y
  rw [Grow.energy,wt,State.onAlgebra_mean,wt]
  exact y


end Gibbs.Turn
