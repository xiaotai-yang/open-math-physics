import Gibbs.Flux.Correction

/-! # Integrate both one-jump bounds against one common error envelope -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {J : ℝ → Op (μ × κ)} {V : Op (μ × κ)} {g : ℝ → ℝ}

theorem Seed.integrated (k : Seed J V) (v : (Y*Yᴴ).PosDef) (h : Y*Yᴴ ≤ D)
    (q : N.PosSemidef) {m : Op μ} (a : m.IsHermitian) (i : Integrable g)
    (e : ∀ u, charge m D N Y (J u) ≤ g u) :
    (2 * (∫ u, squareAt D N Y (J u)) ≤
      2 * (∫ u, current (vec Y) (testOp m Y) (J u)) + ∫ u, g u) ∧
    (2 * (∫ u, current (vec Y) (testOp m Y) (J u)) ≤
      2 * (∫ u, squareAt D N Y (J u)) + (∫ u, surplus D Y (J u)) + ∫ u, g u) := by
  have j := (k.balance (vec Y) (herm a v)).1.const_mul 2
  have l := (k.squares Y D N).const_mul 2
  have s := k.extra Y D
  constructor
  · have p := integral_mono l (j.add i) fun u => (lower v h q m (J u)).trans
      (add_le_add_right (e u) _)
    simpa only [Pi.add_apply,integral_add j i,integral_const_mul] using p
  have o (u : ℝ) : matHsNorm (error m D N Y (J u))^2 ≤ g u :=
    le_trans (le_add_of_nonneg_left (by positivity)) (e u)
  have p := integral_mono j ((l.add s).add i) fun u =>
    (upper (Trial.enlarge v h) q m Y (J u)).trans (add_le_add_right (o u) _)
  simpa only [integral_add' (l.add s) i,integral_add' l s,integral_const_mul] using p


end Gibbs.Flux
