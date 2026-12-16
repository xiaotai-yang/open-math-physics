import Gibbs.Patch.Mixed

/-! # The two prescriptions are consistent on overlapping buffers -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

def Compatible (Λ W Q T : Region d) (R : ℕ) :=
  ∀ X, X ⊆ Λ → Small X R → ¬Disjoint X Q → ¬Disjoint X T → X ⊆ W ∨ Disjoint X W

lemma swapped (t : T ⊆ H.sites) (v : RangeOn H.sites H.D R)
    (u : Compatible H.sites W Q T R) :
    Same H t (flip H.sites W (energy H W Q).mat) := by
  rw [Same,energy,Energy.ofHermitian_mat,mixed,map_sum,pair_sum,← Finset.sum_sub_distrib]
  intro Y
  refine Commute.sum_left _ _ _ fun X h => ?_
  have x := (mem_supports.mp h).2
  simp only [choosePair,term_eq x]
  split
  · rw [twice,sub_self];exact Commute.zero_left _
  · rename_i k
    by_cases z : Disjoint X T
    · exact away t x z _ W _
    by_cases y : H.D X = 0
    · rw [y,map_zero,duplicate,map_zero,map_zero,add_zero,map_zero,sub_self]
      exact Commute.zero_left _
    rw [← pair_local,exchange_sites,untouched (u X x (v X h y) k z),sub_self]
    exact Commute.zero_left _

lemma mixed_inputs (q : Q ⊆ H.sites) (t : T ⊆ H.sites)
    (v : RangeOn H.sites H.D R) (u : Compatible H.sites W Q T R) :
    ∃ D : Energy (Rep H.sites), Same H q D.mat ∧ Same H t (D.relabel (exchange _ W)).mat :=
  ⟨energy H W Q,original q,by rw [Energy.relabel_mat];exact swapped t v u⟩

lemma swap_away (a : Apart (40*s) A C) : Disjoint A (hood Λ C (20*s)) := by
  refine disjoint_left.mpr fun x h v => ?_
  obtain ⟨_,y,k,m⟩ := mem_hood.mp v
  exact a x h y k (m.symm.mono (by omega))

end Patch
end Gibbs
