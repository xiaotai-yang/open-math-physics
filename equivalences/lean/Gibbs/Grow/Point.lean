import Gibbs.Grow.Cost

/-! # A local generator applied to one term of the failure count -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

lemma point (f : Direct.Frame w U (reference H) τ C c)
    (l : Contract.Good d (q+q) C c u)
    {A : Op (Block H)} (h : Tiny (Layout.data d) x (q+q) a A)
    (k : A.IsHermitian) (e : A * (reference H).mat = 0)
    (ρ : State (Block H)) :
    wt ρ A ≤ Nearest.factor q*Nearest.factor (q+q)*(a*u)*
      avg w (input U f.unit ρ τ) q x ^ 2 := by
  let B : Op ((FinitePatch.plus G).V H.sites) := Direct.lift U A
  have t : Tiny (FinitePatch.plus G) x (q+q) (a*u) B :=
    l (Direction.pulls f.unit f.quasi f.coeff) (Moment.left G h)
  have z : B * (w.state H.sites).mat = 0 := Direct.lift_zero f.unit f.out e
  have y : Bᴴ * (w.state H.sites).mat = 0 := by
    rw [show Bᴴ = B from (Direct.lift_herm U k).eq,z]
  refine le_trans (le_of_eq (Direct.lift_mean f.unit ρ τ A).symm) ?_
  exact (Complex.re_le_norm _).trans (Smear.quadratic (v:=w) t z y (input U f.unit ρ τ))


end Gibbs.Grow
