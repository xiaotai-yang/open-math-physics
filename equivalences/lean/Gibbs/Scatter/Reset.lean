import Gibbs.Scatter.Average
import Gibbs.Pulse.Theorem

/-! # Reset only a specified set of tracial spins -/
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

structure Idle (H : Sample d) (I : Finset H.sites) : Prop where
  vacuum : ∀ i ∈ I, ∀ j, Pulse.displace (Pulse.site i j) * (reference H).mat = 0
  fixed : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (σ : State κ), ∀ i ∈ I,
    Push (amplify (twirl i) κ) (H.target.prod σ) (H.target.prod σ)

def Exposed (H : Sample d) (I : Finset H.sites) (ρ : State (H.Space × κ)) (σ : State κ) :=
  ∀ X, (∀ i ∈ I, amplify (twirl i) κ X = X) → (H.target.prod σ).mean X = ρ.mean X

def perSite (D : Op (H.Space × κ)) (T : Op (H.Space × ν))
    (P : Matrix (H.Space × κ) (H.Space × ν) ℂ) (i : H.sites) :=
  Ensemble.price D T P Pulse.uniform (Pulse.row κ i) (Pulse.row ν i)

lemma reset (h : Idle H I) (t : Exposed H I ρ σ)
    (v : ρ.mat = P*Pᴴ) (p : ρ.mat.PosDef) (e : ∀ i, ρ.mat ≤ D i) (l : ∀ i, Pᴴ*P ≤ T i) :
    ρ.entropy (H.target.prod σ) ≤ ∑ i : I, perSite (H:=H) (D i.val) (T i.val) P i.val := by
  refine Ensemble.all v p (fun i : I => qubit_reset (κ:=κ) i.val)
    (fun i j => qubit_commute i.val j.val) (fun i => D i.val) (fun i => T i.val)
    (fun i => e i.val) (fun i => l i.val) (fun _ => Pulse.uniform)
    (fun _ _ => by norm_num [Pulse.uniform]) (fun _ => Pulse.normalized)
    (fun i => Pulse.row κ i.val) (fun i => Pulse.row ν i.val)
    (fun i => Pulse.unit κ i.val) (fun i => Pulse.unit ν i.val)
    (fun i => h.fixed _ σ i.val i.property) ?_ (fun _ _ => Pulse.readout)
  exact fun X a => t X (fun i g => a ⟨i,g⟩)


end Gibbs.Scatter
