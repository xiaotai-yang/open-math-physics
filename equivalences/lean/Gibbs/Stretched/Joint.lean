import Gibbs.Stretched.Cover

/-! # Use the same prepared state for the reference and the changed system -/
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
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

open Register.Vacuum
variable {D G : Layout d} {σ ρ : State (D.V Λ)}
  {w : Vacuum (D.pair G)} {W : Op (D.V Λ × G.V Λ)}

lemma local_to_arbitrary (u : Range (D.pair G) W r) (i : I ⊆ Λ)
    (m : r+r ≤ M*z) (h : 0 < z) (p : 0 ≤ 2*(δ+ε)+ζ)
    (q : Checks D G σ ρ (w.post u) (hood Λ I (r+r)) (r+2*z+r) δ ε ζ) :
    Within (ρ.onAlgebra (D.incl i))
      ((dataState (D := D) (G := G) (w.post u)).onAlgebra (D.incl i))
      (sqrt I.card * totalLoss d M (2*(δ+ε)+ζ)) := by
  apply forget_right (D := D) (G := G) i ρ ((w.post u).onAlgebra (rightOp _ _)) (w.post u)
  apply compare_arbitrary (v := w) u i h p m
  intro Y a e c
  have j : hood Λ Y r ⊆ hood Λ I (r+r) := grow_hood a le_rfl
  have k : (hood Λ Y r).Nonempty := e.mono (sub_hood (a.trans hood_sub))
  obtain ⟨b,T,t,x,y⟩ := q hood_sub j k (small_hood c Λ r)
  exact cell (w := w) u (a.trans hood_sub) x y b

lemma bilateral (u : Range (D.pair G) W r) (i : I ⊆ Λ)
    (m : r+r ≤ M*z) (h : 0 < z) (p : 0 ≤ 2*(δ+ε)+ζ) (t : 0 ≤ ζ)
    (q : Checks D G σ ρ (w.post u) (hood Λ I (r+r)) (r+2*z+r) δ ε ζ) :
    Within (ρ.onAlgebra (D.incl i)) (σ.onAlgebra (D.incl i))
      (sqrt I.card * (2 * totalLoss d M (2*(δ+ε)+ζ))) := by
  have a : Checks D G σ σ (w.post u) (hood Λ I (r+r)) (r+2*z+r) δ ε ζ :=
    fun _ g l e b => ⟨(Within.refl _).relax t,(q g l e b).2⟩
  rw [two_mul, mul_add]
  exact (local_to_arbitrary u i m h p q).trans (local_to_arbitrary u i m h p a).symm

end Iteration
end Gibbs
