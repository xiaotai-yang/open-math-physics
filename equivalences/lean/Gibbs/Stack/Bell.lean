import Gibbs.Stack.Marginal

/-! # Every translated idle layer sees the same Bell product -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}

lemma reads (w : Copy H K (slice d 0)) (l : S ⊆ rest H K (slice d 0))
    (A : Op (Patch.Rep S)) :
    (reference K).mean (sites (l.trans sdiff_subset) A) = (bell S).mean A := by
  have h := same_tests (bell_local l) A
  rw [State.onAlgebra_mean] at h
  rw [← sites_trans l sdiff_subset,StarAlgHom.comp_apply,Idle.idle w,h]

lemma translated {Λ : Region d} {S : Region (d+1)} (e : Bits S ≃ Bits Λ)
    (A : Op (Patch.Rep Λ)) :
    (bell S).mean (Alignment.both (renameOp e) A) = (bell Λ).mean A := by
  have h : (CKG.flat (Bits S)).mat = ((CKG.flat (Bits Λ)).relabel e).mat := by
    simp [Energy.relabel_mat]
  have k := relabel_energy e h (e:=renameOp e) (f:=StarAlgHom.id ℂ _) (fun _ => rfl)
  rw [bell,(RealForm.rename e).both_mean,same_tests k]
  rfl

lemma vacuum (w : Copy H K (slice d 0)) (h : 1 ≤ s)
    (l : slab H.sites s 1 ⊆ K.sites) :
    Sees (reference K) (data l).map (bell H.sites) := by
  have a : H.sites.map (slice d s) ⊆ rest H K (slice d 0) := by
    apply subset_sdiff.mpr
    refine ⟨lift_inside l,?_⟩
    rw [←one,←one]
    exact (disjoint H.sites h).symm
  intro A
  change (reference K).mean (Alignment.both (put (lift_inside l)) A) = _
  rw [put,both_comp,StarAlgHom.comp_apply,←sites,reads w a,translated]
  rfl

end Gibbs.Stack
