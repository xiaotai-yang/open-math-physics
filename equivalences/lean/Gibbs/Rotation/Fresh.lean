import Gibbs.Rotation.Update

/-! # A null test with the new auxiliary marginal -/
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
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}
variable {G : Layout d} {j : T ⊆ Λ} {a s : ℕ}
  {Ω : Op (D.V Λ × G.V Λ)} {w : Vacuum (D.pair G)}
  {H : Sample d} {F : Family d}
open Contraction
variable {n k L : ℕ} {σ : State (D.V Λ)}
  {Z : Op (D.V Λ × G.V Λ)}

lemma null_on {B : Op (D.V Λ × G.V Λ)} {ξ : State (D.V Λ × G.V Λ)}
    (y : Decouples.{0} (D.incl i) (σ.onAlgebra (D.incl i)) A)
    (f : wt ξ (leftOp _ _ A) ≤ δ)
    (a : Local (D.pair G) i B) (p : Projection B) (q : ξ.mean B = 0) :
    ((replace (D := D) (G := G) σ ξ).mean B).re ≤ 2*δ := by
  obtain ⟨Y,e⟩ := local_levels a
  rw [← e] at p q ⊢
  simpa only [add_zero] using null_weight y f (Within.refl _) (from_map p) q

lemma new_cell (u : Range (D.pair G) Ω r) (v : Range (D.pair G) Z t)
    (v' : Range (D.pair G) (Ω*Z) k)
    (b : Adequate _ w (adjusted v.unit (w.residual u σ)) M z ε)
    (i : I ⊆ Λ) (e : Effect A) (a : Local D j A) (h : Small (hood Λ T k) (M*z))
    (g : wt σ A ≤ η)
    (y : Decouples.{0} (D.incl (hood_sub : hood Λ I k ⊆ Λ))
      (σ.onAlgebra (D.incl (hood_sub : hood Λ I k ⊆ Λ))) A) :
    w.loss (w.residual v' σ) i ≤ 2*(4*η+ε) := by
  have m := new_test u v v' b e a h
  have f : wt (w.post v') (leftOp _ _ A) ≤ 4*η+ε := m.trans (by gcongr)
  have t := v'.push i (w.fail_local i)
  have q : (w.post v').mean (back (Ω*Z)ᴴ (w.failOn i)) = 0 :=
    (invert v'.unit (w.state Λ) (w.failOn i)).trans (w.no_loss i)
  have p := back_proj (show (Ω*Z)ᴴ ∈ unitary _ from Unitary.star_mem v'.unit) (w.failure i)
  rw [Vacuum.loss,Vacuum.residual,reverseState,state_mean]
  exact null_on (D := D) (G := G) (ξ := w.post v') y f t p q

end Rotation
end Gibbs
