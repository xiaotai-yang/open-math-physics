import Gibbs.Weighted.Cell

/-! # Sum all the errors with one failure count -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

def coeff (S : Setup F p q) := (Nearest.factor q*S.u*Weight.budget d)^2

def amount (S : Setup F p q) (H : Sample d) (E ε : ℝ) :=
  coeff S * E + Fintype.card H.sites * ε

def billAt (S : Setup F p q) (H : Sample d) (w : Skew.Rates S) (a r E ε : ℝ) :=
  3 * price S w a r * amount S H E ε

lemma triple (H : Sample d) (z : H.sites → ℝ) (b ε : ℝ) :
    ∑ i : H.sites × Axis, b * (z i.1 ^2+ε) =
    3*b*((∑ i, z i ^2)+ Fintype.card H.sites*ε) := by
  rw [Fintype.sum_prod_type]
  simp only [Axis,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    Finset.sum_add_distrib,Nat.cast_ofNat]
  ring

lemma budget (S : Setup F p q) {t₀ : Reduction.Ready w₀ U τ S.A S.c}
    (w : Skew.Rates S) (s : step d ≤ q) (h : unitVec (vec Y)) (e : 0 ≤ a) :
    ∑ i : H.sites × Axis,
      price S w a r * (S.profile t₀ h f g i.1.val ^ 2 + ε) ≤
        billAt S H w a r (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  rw [triple H (fun i => S.profile t₀ h f g i.val)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (S.budget t₀ h s f g) _)
    (mul_nonneg (by norm_num) (price_nn S w e r))

end Gibbs.Weighted
