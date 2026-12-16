import Gibbs.Scatter.Integrate

/-! # Charge the skew drift only at the seed site -/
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

def skew (H : Sample d) (j : H.sites × Axis) :=
  Flux.skew H.energy (onsite H.sites j)

lemma skew_kernel (H : Sample d) (j : H.sites × Axis) :
    (skew H j)ᴴ = -skew H j ∧ skew H j * (reference H).mat = 0 := by
  have z := Synthesis.kills H.energy (onsite_hermitian H.sites j)
  constructor
  · rw [skew,Flux.skew,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]
  change (_ - _) * (purification H.energy.gibbs).mat = _
  rw [Matrix.sub_mul,z.2,z.1,sub_zero]

lemma skew_bound [Nonempty μ] [Nonempty κ]
    (t₀ : Reduction.Ready w₀ U τ S.A S.c) (h : unitVec (vec Y)) (o : (Y*Yᴴ).PosDef)
    (k : H ∈ F) (v : RealForm g) (w : Weighted.Constants S)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (j : H.sites × Axis) :
    |Skew.work H f g Y (V (skew H j))| ≤
      Weighted.turning S w.skew (w.weight*b) * localCost (S.profile t₀ h f g) ε j.1.val := by
  have z := w.estimates.loss k j.1 j.2
  have l := m.localize (DecaySpace.sub (Moment.star z) z)
  rw [add_mul] at l
  have y := (skew_kernel H j)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right η) (Weighted.turning_nn S w.skew (mul_nonneg w.estimates.coef.le m.nonneg)))
  exact Skew.physical (i:=j.1) k v h o t₀ w.skew.fromProduct w.skew.toProduct
    (by rw [←embed_star,y.1,map_neg]) (m.kills y.2) l


end Gibbs.Scatter
