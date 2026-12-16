import Gibbs.FirstOrder.Support

/-! # An auxiliary block has exactly the same error as a physical column -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}
variable [Nonempty μ] [Nonempty κ] {i : H.sites}
variable (l : LocalError.Levels B T H f g Y x q p C K ε b₀ X N)

def frame (H : Sample d) (G : Layout d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) :=
  extend (tensorOp f g) (G.V H.sites)

def coefficients (H : Sample d) (G : Layout d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (A : Direction.Coeff H G) :
    Table H ((μ × κ) × G.V H.sites) := fun y j v => frame H G f g (A y j v)

def blocks (B : Binning.Bins r δ) (H : Sample d) (G : Layout d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) :
    Table H ((μ × κ) × G.V H.sites) :=
  fun y j v => leftOp _ _ (residue B H f g y j v)

omit [Nonempty μ] [Nonempty κ] in
lemma expanded (B : Binning.Bins r δ) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (A : Direction.Coeff H G) :
    frame H G f g (Direction.operator B H G A) =
      assemble B (coefficients H G f g A) (blocks B H G f g) := by
  simp only [frame,Direction.operator,Direction.attach,map_sum,map_mul,extend_left]
  rfl

omit [Nonempty μ] in
include l in
lemma auxiliary (h : RealForm g) (a : Alignment.Pure τ)
    (y : H.sites) (j : Axis) (v : ℝ) (t : v ∈ B.points) :
    error (leftOp _ (G.V H.sites) (level H f Y X N))
      (vec Y ⊗ₖ τ.mat) (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat)
      (blocks B H G f g y j v) ≤ rowCost B d T C * (b₀ x + √ε) * width x y.val ^ q := by
  rw [blocks,error_tensor a]
  exact column l h y j v t

end Gibbs.FirstOrder
