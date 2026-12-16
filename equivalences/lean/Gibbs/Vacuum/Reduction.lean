import Gibbs.Vacuum.Cell

/-! # Local purity tests determine a larger joint marginal -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
namespace Vacuum
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}
variable {G : Layout d} {ρ σ : State (D.V Λ)} {ξ : State (D.V Λ × G.V Λ)}
  {ζ : ℝ} {W : Op (D.V Λ × G.V Λ)}

variable {w : Vacuum (D.pair G)} {z M : ℕ}

def Checks (D G : Layout d) {Λ : Region d} (σ ρ : State (D.V Λ))
    (ξ : State (D.V Λ × G.V Λ)) (S : Region d) (s : ℕ) (δ ε ζ : ℝ) :=
  ∀ ⦃I : Region d⦄ (i : I ⊆ Λ), I ⊆ S → I.Nonempty → Small I s →
    Within (ρ.onAlgebra (D.incl i)) (σ.onAlgebra (D.incl i)) ζ ∧
    ∃ (T : Region d) (t : T ⊆ Λ), Detects D σ i t δ ∧
      Within ((dataState (D := D) (G := G) ξ).onAlgebra (D.incl t))
        (σ.onAlgebra (D.incl t)) ε

lemma local_to_joint (u : Range (D.pair G) W r) (i : I ⊆ Λ)
    (m : Small (hood Λ I r) (M*z)) (h : 0 < z)
    (p : 0 ≤ 2*(δ+ε)+ζ)
    (q : Checks D G σ ρ (w.post u) (hood Λ I (r+r)) (r+2*z+r) δ ε ζ) :
    Within (ρ.onAlgebra (D.incl i))
      ((dataState (D := D) (G := G) (w.post u)).onAlgebra (D.incl i))
      (totalLoss d M (2*(δ+ε)+ζ)) := by
  apply forget_right (D := D) (G := G) i ρ ((w.post u).onAlgebra (rightOp _ _)) (w.post u)
  apply compare_many (v := w) u i h p m
  intro Y a e c
  have j : hood Λ Y r ⊆ hood Λ I (r+r) := grow_hood a le_rfl
  have k : (hood Λ Y r).Nonempty := e.mono (sub_hood (a.trans hood_sub))
  obtain ⟨b,T,t,x,y⟩ := q hood_sub j k (small_hood c Λ r)
  exact cell (w := w) u (a.trans hood_sub) x y b

theorem reduction (u : Range (D.pair G) W r) (i : I ⊆ Λ) (h : 0 < z)
    (p : 0 ≤ 2*(δ+ε)+ζ) (m : Small (hood Λ I r) (M*z))
    (q : Checks D G σ ρ (w.post u) (hood Λ I (r+r)) (r+2*z+r) δ ε ζ)
    (a : Within ((dataState (D := D) (G := G) (w.post u)).onAlgebra (D.incl i))
      (σ.onAlgebra (D.incl i)) ε) :
    Within (ρ.onAlgebra (D.incl i)) (σ.onAlgebra (D.incl i))
      (totalLoss d M (2*(δ+ε)+ζ) + ε) :=
  (local_to_joint (w := w) u i m h p q).trans a

end Vacuum
end Register
end Gibbs
