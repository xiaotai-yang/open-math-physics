import Gibbs.Recovery.Lattice

/-! # Uniform window bound in the arbitrary exterior model -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}

lemma subframe {μ : Type*} [Fintype μ] [DecidableEq μ] (g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ)
    (i : I ⊆ Q) (q : Q ⊆ Λ) :
    Frame (i.trans q) g ((g.comp (localOp q)).comp (localOp i)) := by
  have b : (g.comp (localOp q)).comp (localOp i) = g.comp (localOp (i.trans q)) := by
    ext A : 1
    simp only [StarAlgHom.comp_apply,localOp_trans]
  rw [b]
  exact basic_frame _ _

end Gibbs.Recovery

open Gibbs.Recovery
namespace Gibbs
variable {d R r : ℕ} {F : Family d} {S : Sample d} {I Q : Region d} {J : ℝ}

theorem Bounds.bath_window (b : Bounds F R J) (m : S ∈ F)
    (i : I ⊆ Q) (q : Q ⊆ S.sites) (h : I.Nonempty) (k : hood S.sites I r ⊆ Q)
    (E : Exterior S.sites Q) :
    windowGap (E.energy S.energy).gibbs (localOp i)
        ((leftOp S.Space (Bath E.m)).comp (localOp q)) ≤
      windowConstant d R J * (1 + cutMass S.sites I S.D) * exp (-windowRate d R J * r) := by
  let g := leftOp S.Space (Bath E.m)
  apply lattice_window (subframe g i q) (basic_frame q g) h k S.herm (b.range S m)
    b.nonneg (b.incident S m) (A := 0) isHermitian_zero E.herm (E.off q)
  rw [Exterior.energy_mat, Sample.energy_mat,map_zero,map_zero,add_zero]
  rfl

end Gibbs
