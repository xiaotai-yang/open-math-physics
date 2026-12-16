import Gibbs.Vacuum.Detect

/-! # Data changes with a clean neighborhood keep the vacuum failure small -/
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

lemma fail_local (v : Vacuum D) (i : I ⊆ Λ) : Local D i (v.failOn i) :=
  ⟨1-(v.state I).mat,by rw [map_sub,map_one];rfl⟩

abbrev residual (v : Vacuum (D.pair G)) (u : Range (D.pair G) W r) (ρ : State (D.V Λ)) :=
  reverseState u (replace (D := D) (G := G) ρ (v.post u))

variable {w : Vacuum (D.pair G)}

theorem cell (u : Range (D.pair G) W r) (i : I ⊆ Λ)
    (k : Detects D σ (hood_sub : hood Λ I r ⊆ Λ) t δ)
    (h : Within ((dataState (D := D) (G := G) (w.post u)).onAlgebra (D.incl t))
      (σ.onAlgebra (D.incl t)) ε)
    (j : Within (ρ.onAlgebra (D.incl (hood_sub : hood Λ I r ⊆ Λ)))
      (σ.onAlgebra (D.incl (hood_sub : hood Λ I r ⊆ Λ))) ζ) :
    w.loss (w.residual u ρ) i ≤ 2*(δ+ε)+ζ := by
  have a := u.push i (w.fail_local i)
  have b : (w.post u).mean (back Wᴴ (w.failOn i)) = 0 :=
    (invert u.unit (w.state Λ) (w.failOn i)).trans (w.no_loss i)
  have p := back_proj (show Wᴴ ∈ unitary _ from Unitary.star_mem u.unit) (w.failure i)
  have z := detect_null (D := D) (G := G) (ξ := w.post u) k h j p a b
  rw [loss,residual,reverseState,state_mean]
  exact z

end Vacuum
end Register
end Gibbs
