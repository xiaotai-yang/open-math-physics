import Gibbs.Deposit.Upper

/-! # The resulting estimate contains no column regularization -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Deposit
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted ApplyWeight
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
  {U₀ : H.sites → Op (H.Space × κ)}

def priceQ (b : Constants S) := 2*jumpFee b

def priceE (b : Constants S) :=
  (priceQ b*ApplyWeight.overhead S + expense S + b.cost) * Weighted.coeff S

lemma priceQ_nn (b : Constants S) : 0 ≤ priceQ b := mul_nonneg (by norm_num) (jumpFee_nn _)

lemma priceE_nn (b : Constants S) : 0 ≤ priceE b :=
  mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (priceQ_nn _) (overhead_nn _))
    (expense_nn _)) b.nonnegative) (sq_nonneg _)

lemma remove (b : Constants S) (H : Sample d) (Q V J E : ℝ)
    (h : ∀ ε > 0, s ≤ charge b H Q V J E ε) :
    s ≤ J + priceQ b*(Q+V) + priceE b*E := by
  have f : Continuous (fun ε => charge b H Q V J E ε) := by
    unfold charge amount
    fun_prop
  apply (Skew.at_origin f h).trans_eq
  unfold charge amount priceE priceQ
  ring

theorem upper [Nonempty κ] [Nonempty ν] (b : Constants S)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (y : ρ.mat = P*Pᴴ) (j : ρ.Faithful) (o : σ.Faithful) (z : Lift.Amplitude R P)
    (a : Start.Covers S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P U₀)
    (u : ∀ i, atSite H κ i R.mat ≤ U₀ i) :
    production H σ ρ ≤ (∑ i, term H R ρ.mat U₀ i) + priceQ b *
      (Start.potential S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P U₀ +
        ∑ i, Envelope.mass (U₀ i)) + priceE b * Grow.energy L R := by
  obtain ⟨U,T,t₀,m⟩ := c.prepared
  rw [y]
  exact remove b H _ _ _ _ fun _ η => with_noise b k t₀ m y j o z a u η

end Gibbs.Deposit
