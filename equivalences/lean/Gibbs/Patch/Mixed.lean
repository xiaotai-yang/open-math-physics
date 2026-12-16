import Gibbs.Patch.Pair

/-! # Use the original interactions near the output and the exchanged ones elsewhere -/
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

def choosePair (H : Sample d) (W Q X : Region d) : Op (Rep H.sites) :=
  let P := duplicate (term H.sites H.D X)
  if Disjoint X Q then flip H.sites W P else P

def mixed (H : Sample d) (W Q : Region d) : Op (Rep H.sites) :=
  ∑ X ∈ supports H.sites, choosePair H W Q X

lemma mixed_hermitian (H : Sample d) (W Q : Region d) : (mixed H W Q).IsHermitian := by
  rw [IsHermitian,mixed,conjTranspose_sum]
  refine sum_congr rfl fun X h => ?_
  have k := pair_herm (embed_hermitian (localOp (mem_supports.mp h).2) (H.herm X h))
  simp only [choosePair,term_eq (mem_supports.mp h).2]
  split
  · exact (embed_hermitian _ k).eq
  · exact k.eq

def energy (H : Sample d) (W Q : Region d) :=
  Energy.ofHermitian (mixed H W Q) (mixed_hermitian H W Q)

def Same (H : Sample d) (q : Q ⊆ H.sites) (D : Op (Rep H.sites)) :=
  Fixed (sites q) (D - duplicate (total H.sites H.D))

lemma away (q : Q ⊆ Λ) (x : X ⊆ Λ) (e : Disjoint X Q) (Z : Op (Bits X)) (W : Region d) :
    Fixed (sites q) (flip Λ W (duplicate (localOp x Z)) - duplicate (localOp x Z)) := by
  rw [← pair_local,exchange_sites,← map_sub]
  exact separate x q e _

lemma original (q : Q ⊆ H.sites) :
    Same H q (energy H W Q).mat := by
  rw [Same,energy,Energy.ofHermitian_mat,mixed,pair_sum,← Finset.sum_sub_distrib]
  intro Y
  refine Commute.sum_left _ _ _ fun X h => ?_
  have x := (mem_supports.mp h).2
  simp only [choosePair,term_eq x]
  split
  · rename_i e;exact away q x e _ W _
  · rw [sub_self];exact Commute.zero_left _

end Patch
end Gibbs
