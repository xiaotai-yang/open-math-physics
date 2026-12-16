import Gibbs.CommonFlow.Contraction

/-! # Differential estimates for a corrected motion with additive local errors -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

theorem moving (l : Good L)
    (d : HasDerivAt f (dual L (f s) + F) s)
    (e : HasDerivAt g (dual L (g s)) s)
    (u : HasDerivAt h (dual L (h s) + (B+V)) s)
    (p : (f s).PosDef) (q : (g s).PosDef)
    (v : g s = Y*Yᴴ) (w : h s = Z*Yᴴ) (m : Z*Zᴴ ≤ f s) :
    ∃ r : ℝ, HasDerivAt (fun t => Information.metric (f t) (g t) (h t)) r s ∧
      r ≤ Information.metric (f s) (g s) (h s) + Information.metric (f s) (g s) B +
        2*trNorm V + trNorm F := by
  refine ⟨_,KernelFlow.metric d e u p q,?_⟩
  have i := metric l p q (h s)
  rw [v] at q
  rw [v,w] at i ⊢
  apply (errors p q m _ _ _ _ _ _).trans
  gcongr
  exact add_le_of_nonpos_left i

theorem extra (d : HasDerivAt f (dual L (f s) + F) s)
    (e : HasDerivAt g (dual L (g s)) s)
    (p : (f s).PosDef) (q : (g s).PosDef) (w : g s ≤ f s) :
    ∃ r : ℝ, HasDerivAt (fun t => Information.divergence (g t) (f t)) r s ∧
      r ≤ change (f s) (g s) (dual L (f s)) (dual L (g s)) + trNorm F := by
  refine ⟨_,KernelFlow.divergence d e p q,?_⟩
  rw [change,Skew.add,change,←add_assoc]
  exact add_le_add le_rfl ((le_abs_self _).trans (deficit p q w F))

end Gibbs.CommonFlow
