import Gibbs.Transit.Cell

/-! # The exact derivative comparison for the scalar moving metric -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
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

theorem full [Nonempty κ] (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful)
    (B : Binning.Bins r δ) :
    AtMost (fun s => value B H (path H M₀ s)) t
      (value B H R.mat + DriftMetric.driftLoad B H R.mat + BlockFlow.errors B H R.mat) := by
  obtain ⟨P,z⟩ := Lift.purify R
  let f (a : H.sites × Axis) (u s : ℝ) :=
    DriftMetric.atIndex B H (path H M₀ s) a.1 (cell B H a.1 a.2 u)
  let g (a : H.sites × Axis) (u : ℝ) :=
    DriftMetric.atIndex B H R.mat a.1 (cell B H a.1 a.2 u) +
    DriftMetric.atIndex B H R.mat a.1 (push H (cell B H a.1 a.2 u)) +
    BlockFlow.error B H R.mat a.1 a.2 u
  have y (a) := collect B.points (f a) (g a) (cell_rule w p z B a.1 a.2)
  have u := collect univ (fun a s => ∑ b ∈ B.points, f a b s)
    (fun a => ∑ b ∈ B.points, g a b) (fun i _ => y i)
  simp only [g,sum_add_distrib] at u
  exact u

def rate (S : Setup F p q) (v a r b : ℝ) :=
  1 + DriftMetric.coefficient S v a + BlockFlow.cost S r b

lemma rate_nn (S : Setup F p q) (v a r : ℝ) (z : 0 < b) :
    0 ≤ rate S v a r b :=
  add_nonneg (add_nonneg zero_le_one (DriftMetric.coefficient_nn _ _ _))
    (BlockFlow.cost_nn _ _ z)

lemma compare {Q E A B : ℝ} (i : 0 ≤ Q) (j : 0 ≤ E)
    (v : A ≤ a * (Q+E)) (w : B ≤ b*E) (y : 0 ≤ b) :
    Q + A + B ≤ (1+a+b)*(Q+E) := by
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (le_add_of_nonneg_right j) v)
    (w.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left i) y))


end Gibbs.Transit
