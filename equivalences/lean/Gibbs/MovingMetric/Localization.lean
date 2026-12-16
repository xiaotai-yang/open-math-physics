import Gibbs.MovingMetric.Rates

/-! # The bin operators are local and both drift commutators annihilate the reference -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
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

def size (r a : ℝ) := 2 * (a * DecaySpace.mass r)

lemma size_pos (r : ℝ) (v : 0 < a) : 0 < size r a :=
  mul_pos two_pos (mul_pos v (DecaySpace.mass_pos _))

lemma small_cell {R : ℝ} (e : Reach.Estimates F p R a) (k : H ∈ F)
    (B : Binning.Bins r δ) (i : H.sites) (j : Axis) (u : ℝ) :
    Tiny (Layout.data d) i.val p (size R a) (cell B H i j u) := by
  dsimp only [cell,atSeed,FinitePatch.last,Binning.packet]
  rw [←integral_indicator (B.measurable u)]
  apply Reach.integrate (G:=Layout.data d) (Λ:=H.sites) ((Binning.row_int H.energy (onsite H.sites (i,j))).indicator (B.measurable u))
    ((Reach.finite e.rate).const_mul a) (mul_pos e.coef (DecaySpace.mass_pos R))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (DecaySpace.below _) e.coef.le
  intro v
  by_cases s : v ∈ B.cell u
  · rw [Set.indicator_of_mem s]
    exact e.jump k i j v
  rw [Set.indicator_of_notMem s]
  exact Moment.mono (Moment.zero _ _ _ _) (mul_nonneg e.coef.le (Reach.pos _ _).le)

lemma cell_vanish (B : Binning.Bins r δ) (H : Sample d) (i : H.sites) (j : Axis) (u : ℝ) :
    cell B H i j u * (reference H).mat = 0 :=
  Binning.packet_kills B H.energy (onsite H.sites (i,j)) u

lemma push_vanish (k : A * (reference H).mat = 0) :
    push H A * (reference H).mat = 0 := by
  rw [push,Finset.sum_mul]
  refine sum_eq_zero fun j _ => ?_
  have t : (Synthesis.driftOp H.energy (onsite H.sites j))ᴴ * (reference H).mat = 0 :=
    (Synthesis.kills H.energy (onsite_hermitian _ _)).2
  rw [Lift.bracket,Matrix.sub_mul,Matrix.mul_assoc,k,Matrix.mul_assoc,t,mul_zero,mul_zero,sub_self]

end Gibbs.MovingMetric
