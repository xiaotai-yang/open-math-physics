import Gibbs.Contraction.Inclusion
import Gibbs.Contraction.Fair
import Gibbs.Contraction.Whole

/-! # Recover toward the interior while retaining the entire exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d}

lemma outer_cut (a : S ⊆ Λ) (D : Interaction d) :
    cutMass Λ (Λ \ S) D = cutMass Λ S D := by
  have t : Λ \ (Λ \ S) = S := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => not_not.mp (fun k => h.2 ⟨h.1,k⟩),fun h => ⟨a h,fun v => v.2 h⟩⟩
  rw [cutMass,cutMass,crossing,crossing,t,union_comm]

theorem recover_in (b : Bounds F R J) (w : H ∈ F) (a : S ⊆ H.sites)
    (h : (H.sites \ S).Nonempty) (i : H.sites \ S ⊆ Q) (q : Q ⊆ H.sites)
    (t : hood H.sites (H.sites \ S) r ⊆ Q) (E : Exterior H.sites S) :
    let ρ := (E.energy H.energy).gibbs
    let f := keep E.m q
    ∃ P : Channel (keep E.m i) f,
      CkgGap.trNorm (ρ.mat - (P.send (ρ.onAlgebra f)).mat) ≤
        recoveryError d R J (cutMass H.sites S H.D) r := by
  obtain ⟨X,x,xv⟩ := exterior_inside a E.off E.herm
  let f := keep E.m q
  let j := keep E.m i
  let g := leftOp H.Space (Bath E.m)
  have k : Frame (i.trans q) g (f.comp j) := by
    rw [show f.comp j = keep E.m (i.trans q) from keep_trans i q]
    exact keep_frame _
  have e : (E.energy H.energy).mat = g (total H.sites H.D) + f (j X) + 0 := by
    rw [Exterior.energy_mat,H.energy_mat,add_zero,← StarAlgHom.comp_apply,
      show f.comp j = keep E.m (i.trans q) from keep_trans i q,← xv]
    rfl
  rw [← outer_cut a]
  exact lattice_recovery k (keep_frame q) h t H.herm (b.range H w) b.nonneg
    (b.incident H w) x isHermitian_zero (fun _ => Commute.zero_left _) e

lemma interior_remote (a : A ⊆ Λ) (i : I ⊆ Q) (q : Q ⊆ Λ) (u : Disjoint A I)
    (X : Op (Bits A)) : Remote (keep m i) (keep m q) (view m a X) := by
  intro Y
  rw [← StarAlgHom.comp_apply,keep_trans]
  exact across a _ u X Y

lemma marker_kept (i : I ⊆ Q) (q : Q ⊆ Λ) (V : Op (Bath m)) :
    ∃ B, (1 : Op (Bits Λ)) ⊗ₖ V = keep m q (keep m i B) := by
  refine ⟨(1 : Op (Bits I)) ⊗ₖ V,?_⟩
  rw [keep_right,keep_right]

end Contraction
end Gibbs
