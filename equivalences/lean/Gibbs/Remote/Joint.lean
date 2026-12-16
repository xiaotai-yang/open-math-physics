import Gibbs.Remote.Product

/-! # A cut identifies an almost product marginal in any exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

def physical (H : Sample d) (E : Exterior H.sites S) (u : U ⊆ H.sites) :=
  (E.energy H.energy).gibbs.onAlgebra ((leftOp H.Space (Bath E.m)).comp (localOp u))

lemma physical_mean (E : Exterior H.sites S) (u : U ⊆ H.sites) (A : Op (Bits U)) :
    (physical H E u).mean A = E.value H.energy (localOp u A) :=
  State.onAlgebra_mean _ _ _

lemma local_product (h : RangeOn H.sites H.D R) (a : Apart r I T) (v : 2*(s+R) ≤ r)
    (u : I ∪ T ⊆ H.sites) (i : I ⊆ I ∪ T) (w : hood H.sites (I ∪ T) s ⊆ S)
    (q : S ⊆ H.sites) (b : InsensitiveAt H (I ∪ T) u s δ) (p : 0 ≤ δ)
    (E : Exterior H.sites S) {A : Op (Bits (I ∪ T))} (k : A.IsHermitian) :
    ProductTest (physical H E u) (localOp i) (reduce (i.trans u) H.target) (5*δ) A := by
  let x : I ⊆ H.sites := i.trans u
  let y : T ⊆ H.sites := Subset.trans subset_union_right u
  let j : hood H.sites I (s+R) ⊆ H.sites := hood_sub
  let K := H.sever j
  let τ := K.gibbs.onAlgebra (localOp u)
  have l : (I ∪ T) \ I ⊆ H.sites \ hood H.sites I (s+R) := by
    intro z t
    exact right_outside y a (by omega) ((mem_union.mp (mem_sdiff.mp t).1).resolve_left
      (mem_sdiff.mp t).2)
  have t : Independent τ (localOp i) := sever_product j u i (sub_hood x) l
  have c (Y : Op (Bits (I ∪ T))) : ‖τ.mean Y - H.target.mean (localOp u Y)‖ ≤ δ * ‖Y‖ := by
    rw [show τ = K.gibbs.onAlgebra (localOp u) from rfl,State.onAlgebra_mean]
    exact b.physical K (cut_away H h a v) Y
  have m (Y : Op (Bits (I ∪ T))) :
      ‖(physical H E u).mean Y - τ.mean Y‖ ≤ 2*δ * ‖Y‖ := by
    rw [physical_mean,two_mul,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (H.target.mean (localOp u Y)) _).trans
      (add_le_add (b (E.shrink w q) Y) ?_)
    rw [norm_sub_rev]
    exact c _
  have d : CkgGap.trNorm ((τ.onAlgebra (localOp i)).mat - (reduce x H.target).mat) ≤ δ := by
    apply (State.tests_iff _ _).mp
    intro Z
    rw [State.onAlgebra_mean,reduce_mean,← localOp_trans i u]
    exact (c _).trans (mul_le_mul_of_nonneg_left (localOp_norm i Z) p)
  exact ((t.near m (by positivity) A).change k d).relax (by linarith)

end Remote
end Gibbs
