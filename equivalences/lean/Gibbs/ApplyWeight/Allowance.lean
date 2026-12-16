import Gibbs.ApplyWeight.Profile

/-! # A fixed squared allowance at each site for all local directions -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
  {D W : Op (μ × κ)}

def allowance (S : Setup F p q) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ)
    (b : Site d → ℝ) (ε : ℝ) (i : H.sites) :=
  price S ^ 2 * avg H i.val (source S H f g Y R b) (center S b i.val ε) ^ 2

lemma allowance_nn (S : Setup F p q) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ)
    (b : Site d → ℝ) (ε : ℝ) (i : H.sites) :
    0 ≤ allowance S H f g Y R b ε i := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem one [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (s : step d ≤ q)
    (m : Start.Covers S.bins H f g Y R)
    (t : Tiny (Layout.data d) i.val (order d p q) a A) (z : A*(reference H).mat = 0) :
    Flux.squareAt (Y*Yᴴ+X) (Yᴴ*Y+N) Y (tensorOp f g A) ≤
      a^2 * allowance S H f g Y R (S.profile t₀ h f g) ε i := by
  have u : 1 ≤ q := by unfold step at s;omega
  rw [←norm]
  apply (pow_le_pow_left₀ (matHsNorm_nonneg _) (direction l k v e u m t z) 2).trans_eq
  unfold allowance
  ring

end Gibbs.ApplyWeight
