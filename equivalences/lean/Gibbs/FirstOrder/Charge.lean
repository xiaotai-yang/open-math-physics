import Gibbs.FirstOrder.Commutator

/-! # The same coefficient estimate with and without auxiliaries -/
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

def field (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) := f (Trim.field H)

def level (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (Y : Matrix μ κ ℂ) (X : Op μ) (N : Op κ) :=
  LocalError.weight (field H f) X N Y

variable (l : LocalError.Levels B T H f g Y x q p C K ε b₀ X N)
include l

lemma native_price (h : Tiny (Layout.data d) z (index d p q) a A) :
    charge (level H f Y X N) (tensorOp f g A) ≤ rate B d p q K T * width x z ^ (q+p)*a := by
  exact combine ((embed_norm _ _).trans h.1) _ _ _ _ (l.regular.localized h)

lemma joint_price {Z : Reduction.Joint H G} (h : Tiny (plus G) z (index d p q) a Z) :
    charge (leftOp _ (G.V H.sites) (level H f Y X N))
      (tensorOp (tensorOp f g) (StarAlgHom.id ℂ (Op (G.V H.sites))) Z)
      ≤ rate B d p q K T * width x z ^ (q+p)*a := by
  rw [level,LocalError.weight,Gradient.level,map_sub]
  exact combine ((embed_norm _ _).trans h.1) _ _ _ _ (l.regular.extended h)

end Gibbs.FirstOrder
