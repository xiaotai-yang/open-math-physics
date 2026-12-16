import Gibbs.Scatter.Reset

/-! # Control the row corrections and the cost of four displacements -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Scatter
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

variable {e : H.sites × Axis} {W : Op (Block H)} {w : W ∈ unitary _}
  {V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)} {M₁ : H.sites → Op μ}
  {M₂ : H.sites → Op κ} {α β γ cost gain shift : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}
variable {m : ℕ} {prices₀ : Prices H f g V Y X₀ N₀ m s}
open Information
variable {I : Finset H.sites} {ρ₀ : State (H.Space × κ)} {P₁ : Op (H.Space × κ)}
  {P₂ : Op (H.Space × ν)} {j₀ : Option Axis}

def mass (S : Setup F p q) := 4 * LocalError.cap S.bins d S.cutoff * S.C ^ 2

lemma mass_nn (S : Setup F p q) : 0 ≤ mass S :=
  mul_nonneg (mul_nonneg (by norm_num) (LocalError.cap_nn _ _ _)) (sq_nonneg _)

lemma correction (l : S.Valid t₀ h f g x ε X N) :
    Envelope.mass X ≤ mass S * S.profile t₀ h f g x ^ 2 := by
  have a := l.tests.mass l.shape l.order l.cost_nn l.row
  have t : Envelope.mass (0 : Op μ) = 0 := by simp [Envelope.mass]
  rw [t,mul_zero,add_zero] at a
  apply a.trans_eq
  unfold mass
  ring

lemma per_site (z : P₁.PosDef) (y : P₂.PosSemidef) (i : H.sites)
    (l : ∀ j, Flux.squareAt P₁ P₂ P (Pulse.amplified κ ν i j) ≤ 2^2 * a) :
    perSite (H:=H) P₁ P₂ P i ≤ 3 * Envelope.mass (P₁-P*Pᴴ) + 96*a := by
  refine (Pulse.cost z y P i).trans (add_le_add_right ?_ _)
  have h := Finset.sum_le_sum (s:=univ) fun j _ ↦ l j
  simp only [Flux.squareAt,Pulse.amplitude,sum_const,card_univ,Fintype.card_option,Axis,
    Fintype.card_fin,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  norm_num
  ring

lemma subset {f : H.sites → ℝ} (h : ∀ i, 0 ≤ f i) (I : Finset H.sites) :
    ∑ i : I, f i.val ≤ ∑ i, f i := by
  have u : ∑ i : I, f i.val = ∑ i ∈ I, f i := I.sum_attach f
  rw [u]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h i

end Gibbs.Scatter

