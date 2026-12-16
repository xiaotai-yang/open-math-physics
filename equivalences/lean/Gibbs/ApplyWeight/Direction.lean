import Gibbs.ApplyWeight.Sum

/-! # A single local direction tested against the weighted metric -/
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

def price (S : Setup F p q) := count S.bins * factor S

theorem direction [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (s : 1 ≤ q)
    (m : Start.Covers S.bins H f g Y R)
    (t : Tiny (Layout.data d) i.val (order d p q) a A) (z : A*(reference H).mat = 0) :
    matHsNorm (root (Y*Yᴴ+X) (Yᴴ*Y+N) * (tensorOp f g A*vec Y)) ≤
      price S * a * avg H i.val (source S H f g Y R (S.profile t₀ h f g))
        (center S (S.profile t₀ h f g) i.val ε) := by
  obtain ⟨L,b,d₁⟩ := (S.generates k t₀).1 i t z
  rw [d₁,natural,price,mul_assoc (count _)]
  apply assemble
  intro y j u c
  exact transfer l v e s m (y,j) ⟨u,c⟩ (b y j u)

end Gibbs.ApplyWeight
