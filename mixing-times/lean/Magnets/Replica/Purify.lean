import Magnets.Replica.Projector
import Gibbs.Alignment.Canonical
import Gibbs.Direct.Reference

/-! # The canonical purification is a pure Lee–Yang branch -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Replica
open scoped Kronecker
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

def double (ρ : State (Bits Λ)) :=
  (Alignment.purification ρ).relabel (split Λ)

lemma double_mat (ρ : State (Bits Λ)) : (double ρ).mat = projector (ρ.eval sqrt) := by
  rw [double,State.relabel_mat]
  have e := Alignment.vec_density ρ
  unfold Alignment.Renders at e
  unfold Alignment.purification
  rw [← e]
  rfl

lemma double_mean (ρ : State (Bits Λ)) (A : Op (Bits Λ)) :
    (double ρ).mean (onFactor (split Λ) A) = ρ.mean A :=
  ((Alignment.purification ρ).relabel_mean (split Λ) (leftOp _ _ A)).trans
    (Alignment.purification_left ρ A)

theorem branch (p : Network s (ρ.eval sqrt)) : Branch (polar s) (double ρ) := by
  have h : Alignment.Pure (double ρ) :=
    Alignment.pure_relabel (Alignment.pure_purification _) _
  exact ⟨by rw [double_mat]; exact network p,h.collapse⟩

lemma root {H : Energy (Bits Λ)} (h : Network s (H.power (-(1/2)))) :
    Network s (H.gibbs.eval sqrt) := by
  rw [Direct.canon_root,← H.power_root]
  exact h.scale (inv_ne_zero (sqrt_pos.mpr H.Z_pos).ne')

end Magnets.Lee.Replica
