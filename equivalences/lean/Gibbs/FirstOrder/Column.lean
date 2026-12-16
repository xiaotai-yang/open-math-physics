import Gibbs.FirstOrder.Charge

/-! # A column estimate for each letter in the expansion -/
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

omit [DecidableEq μ] [DecidableEq κ] [Nonempty μ] [Nonempty κ] in
lemma vec_norm (Y : Matrix μ κ ℂ) : matHsNorm (vec Y) = matHsNorm Y := by
  rw [matHsNorm,matHsNorm,matHsNormSq,matHsNormSq,matInner,matInner,vec_inner]

def residue (B : Binning.Bins r δ) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) :
    Table H (μ × κ) :=
  fun y j v => tensorOp f g (atSeed (FinitePatch.last B v) H y j)

omit [Nonempty μ] [Nonempty κ] in
lemma acted (h : RealForm g) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (Y : Matrix μ κ ℂ) (y : H.sites) (j : Axis) (v : ↥B.points) (T : ℝ) :
    residue B H f g y j v.val * vec Y =
      vec (Gradient.test H.energy f g (list B T H (y,j,false,some v)) Y) := by
  rw [residue,atSeed,FinitePatch.last,Binning.packet_eq,is_packet,
    ←LocalError.apply_test f h,Shift.vec_act]

def rowCost (B : Binning.Bins r δ) (d : ℕ) (T C : ℝ) := C+LocalError.cost B d T C

omit [Nonempty μ] [Nonempty κ] in
lemma rowCost_nn (B : Binning.Bins r δ) (d : ℕ) (k : 0 ≤ C) (m : 0 ≤ T) :
    0 ≤ rowCost B d T C := add_nonneg k (LocalError.cost_pos _ _ m k).le

omit [Nonempty μ] in
include l in
lemma column (h : RealForm g) (y : H.sites) (j : Axis) (v : ℝ) (t : v ∈ B.points) :
    error (level H f Y X N) (vec Y) (vec (Gradient.grad (field H f) Y)) (residue B H f g y j v) ≤
      rowCost B d T C * (b₀ x + √ε) * width x y.val ^ q := by
  let i := (y,j,false,some (⟨v,t⟩ : ↥B.points))
  rw [error,dev,acted h f _ _ _ ⟨v,t⟩ T,acted h f _ _ _ ⟨v,t⟩ T,
    ←Shift.vec_act,vec_norm,←show ∀ A B : Matrix μ κ ℂ, vec (A-B) = vec A-vec B from fun _ _ => rfl,
    vec_norm]
  apply (add_le_add (l.value i) (l.first (compatible H f) i)).trans_eq
  rw [rowCost,←add_mul,scaleAt,mul_comm _ (b₀ x+√ε),mul_assoc]

end Gibbs.FirstOrder
