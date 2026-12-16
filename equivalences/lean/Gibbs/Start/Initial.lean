import Gibbs.Start.Pointwise

/-! # Pay for both the initial moving metric and the failure count from entropy production -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}
  {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)}

def needed (b : Constants S) := 1 + cost b * (S.L / Real.pi)

lemma needed_pos (b : Constants S) : 0 < needed b :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (cost_nn _) (div_nonneg S.factor.le pi_pos.le))

lemma failures (u : Expense.Controls H L S.L S.A S.c)
    (j : ρ.Faithful) (o : σ.Faithful) :
    Grow.energy L (Lift.initial ρ) ≤ S.L / π * production H σ ρ := by
  rw [Grow.initial,div_mul_eq_mul_div]
  exact (le_div_iff₀' pi_pos).mpr (u.complete S.factor.le o j)

theorem initial [Nonempty κ] (b : Constants S) (k : H ∈ F)
    (u : Expense.Controls H L S.L S.A S.c) (j : ρ.Faithful) (o : σ.Faithful)
    (a : Covers S.bins H (leftOp H.Space κ) (leftOp H.Space κ) (ρ.eval sqrt) D) :
    potential S.bins H (leftOp H.Space κ) (leftOp H.Space κ) (ρ.eval sqrt) D ≤
      needed b * production H σ ρ := by
  obtain ⟨U,T,t₀,m⟩ := u.prepared
  have y : ρ.mat = ρ.eval sqrt * (ρ.eval sqrt)ᴴ := by
    rw [ρ.sqrt_hermitian.eq,ρ.sqrt_square]
  apply (pointwise b k t₀ m y j o (Lift.start ρ) a).trans
  rw [needed,add_mul,one_mul,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (failures (S:=S) u j o) (cost_nn _)) _

end Gibbs.Start
