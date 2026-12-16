import Gibbs.Turn.Route

/-! # Integrate the local skew estimate on a unitary path -/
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
variable {Z₀ : ℝ → Op μ} {U₀ : ℝ → Op (Block H)} {time : ℝ}

def amount (b : Skew.Rates S) (a t price : ℝ) := 4 * (b.cost * a) * price * t

theorem faithful [Nonempty κ] (l : Route H p q a r time W)
    (e : W ∈ unitary _) (b : Skew.Rates S) (k : H ∈ F) (w : step d ≤ q)
    (c : Expense.Controls H L S.L S.A S.c) (o : σ.Faithful)
    (m : Contract.Good d (level d) S.A S.c u) (a₀ : 0 ≤ s) (p₀ : 0 ≤ u)
    (j : ∀ i, Tiny (Layout.data d) (i:H.sites).val (level d) s (L i))
    (h : ∀ t ∈ Set.Icc 0 time, (Lift.physical (rotate (l.unit t) R)).Faithful) :
    |Transit.entropy H σ (rotate e R).mat - Transit.entropy H σ R.mat| ≤
      amount b a time (price d (s*r) u) * Grow.energy L R := by
  let ν (t : ℝ) := (rotate (l.unit t) R).mat
  let K := 4 * (b.cost * a)
  have y : 0 ≤ K := mul_nonneg (by norm_num) (mul_nonneg (cost_nn b) l.directions.nonneg)
  have point (t : ℝ) (g : t ∈ Set.Icc 0 time) :
      ∃ v, HasDerivAt (fun x ↦ Transit.entropy H σ (ν x)) v t ∧
        |v| ≤ K * (price d (s*r) u * Grow.energy L R) := by
    have q := rotate_deriv R l.unit (l.derivative t) l.directions.total
    obtain ⟨v,f,z⟩ := l.directions.tangent b w k c o (h t g) rfl q
    exact ⟨v,f,z.trans (mul_le_mul_of_nonneg_left (evolution (l.localize t g) c m a₀ p₀ j R) y)⟩
  have z := distance l.duration point
  unfold ν K at z
  rw [starts l,ends l e] at z
  refine z.trans_eq ?_
  unfold amount
  ring


end Gibbs.Turn
