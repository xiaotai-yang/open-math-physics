import Gibbs.FirstOrder.Column

/-! # A common cost for the two expansions -/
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

def order (d p q : ℕ) := index d p q + need d (index d p q) (q+step d)

def price (B : Binning.Bins r δ) (d p q : ℕ) (K T C b : ℝ) :=
  volume B d * (rate B d p q K T * b * rowCost B d T C)

def estimate (B : Binning.Bins r δ) (p q : ℕ) (K T C b a : ℝ)
    (b₀ : Site d → ℝ) (x z : Site d) (ε : ℝ) :=
  price B d p q K T C b * a * scaleAt b₀ (q+p+q) x ε z

omit [Nonempty μ] [Nonempty κ] in
include l in
theorem conclude {V E : Table H ν} (z : Site d) (m : 0 ≤ a) (t : 0 ≤ b)
    (h : ∀ y j r, charge D (V y j r) ≤ rate B d p q K T *
      width x z^(q+p)*(a*b*w (q+step d) z y.val))
    (r₀ : ∀ y j r, r ∈ B.points → error D P Q (E y j r) ≤
      rowCost B d T C * (b₀ x+√ε) * width x y.val ^ q) :
    matHsNorm (dev D P Q (assemble B V E)) ≤ estimate B p q K T C b a b₀ x z ε := by
  have k := rate_pos B d p q T l.regular.incident
  have n := mul_nonneg (rowCost_nn B d l.cost_nn l.cutoff)
    (add_nonneg (l.shape.nn x) (sqrt_nonneg ε))
  apply (total x z (q+p) q (V:=V) (E:=E)
    (fun y j r => (h y j r).trans_eq (by ring)) r₀
    (mul_nonneg k.le (mul_nonneg m t)) n).trans_eq
  rw [estimate,price,scaleAt]
  ring

end Gibbs.FirstOrder
