import Gibbs.LocalError.Shape

/-! # Construct the profile for any idle registers and any normalized amplitude -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}

open Rotation

def prepared (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (h : unitVec (vec Y)) (t : Reduction.Ready w₀ U τ C c) :=
  Direct.input U t.unit (restrict (tensorOp f g) h) τ

lemma at_input (h : unitVec (vec Y)) (t : Reduction.Ready w₀ U τ C c)
    (j : Contract.Good d q C c u) (k : Tiny (Layout.data d) x q a A)
    (n : A * (reference H).mat = 0) :
    matHsNorm (Shift.act (tensorOp f g A) Y) ≤ a*bound w₀ (prepared f g h t) q u x := by
  let ρ := restrict (tensorOp f g) h
  let L := back U (leftOp _ (G.V H.sites) A)
  have y : Tiny (plus G) x q (a*u) L :=
    j (Direction.pulls t.unit t.quasi t.coeff) (Moment.left G k)
  have w := Smear.neutral (ω:=w₀.state H.sites) (σ:=reference H) (τ:=τ) t.unit t.out n
  have e := (sq_eq_sq₀ (nn (prepared f g h t) L) (nn ρ A)).mp
    (Smear.native t.unit ρ τ A)
  have a₁ := Smear.first_bound (v:=w₀) y w (prepared f g h t)
  apply le_trans (le_of_eq ((test (tensorOp f g) h A).trans e.symm))
  exact a₁.trans_eq (by unfold bound;ring)

theorem amplitude (h : unitVec (vec Y)) (t : Reduction.Ready w₀ U τ C c)
    (j : Contract.Good d q C c u) :
    Reads H f g Y q (bound w₀ (prepared f g h t) q u) := by
  intro x a A k n
  exact at_input h t j k n

end Gibbs.LocalError
