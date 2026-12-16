import Gibbs.FirstOrder.Lift

/-! # The same estimate on the prepared auxiliary support -/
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

def Generates (B : Binning.Bins r δ) (H : Sample d) (G : Layout d) (τ : State (G.V H.sites))
    (p q : ℕ) (b : ℝ) :=
  ∀ (i : H.sites) {Z : Reduction.Joint H G} {a : ℝ},
    Tiny (plus G) i.val (order d p q) a Z → Z*((reference H).mat ⊗ₖ τ.mat) = 0 →
    ∃ A : Direction.Coeff H G,
      (∀ (y : H.sites) j r, Tiny (plus G) i.val (index d p q)
        (a*b*w (q+step d) i.val y.val) (A y j r)) ∧
      ∀ Y : Op (Block H), Z*(Y ⊗ₖ τ.mat) = Direction.operator B H G A * (Y ⊗ₖ τ.mat)

def stress (H : Sample d) (G : Layout d) (τ : State (G.V H.sites))
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (X : Op μ) (N : Op κ) (Z : Reduction.Joint H G) :=
  dev (leftOp _ (G.V H.sites) (level H f Y X N))
    (vec Y ⊗ₖ τ.mat) (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat) (frame H G f g Z)

include l in
theorem joint {Z : Reduction.Joint H G}
    (t : Generates B H G τ p q b) (a₁ : Alignment.Pure τ) (h : RealForm g) (v : 0 ≤ b)
    (j : Tiny (plus G) i.val (order d p q) a Z) (u : Z*((reference H).mat ⊗ₖ τ.mat) = 0) :
    matHsNorm (stress H G τ f g Y X N Z) ≤ estimate B p q K T C b a b₀ x i.val ε := by
  obtain ⟨M,c,e⟩ := t i j u
  have r (P : Ket (μ × κ)) : frame H G f g Z * (P ⊗ₖ τ.mat) =
      assemble B (coefficients H G f g M) (blocks B H G f g) * (P ⊗ₖ τ.mat) := by
    rw [←expanded]
    exact support (tensorOp f g) a₁ e P
  rw [stress,dev,r,r]
  exact conclude l i.val (Moment.nonneg j) v
    (fun y j r => joint_price l (c y j r)) (auxiliary l h a₁)

end Gibbs.FirstOrder
