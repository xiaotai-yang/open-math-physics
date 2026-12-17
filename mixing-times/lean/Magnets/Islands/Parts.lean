import Magnets.Islands.Embed
import Magnets.Twin.Copies

/-! # Component generators and their action on products -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

def dynamics (H : Energy (Bits Λ)) := generator H (onsite Λ)
def sectionOp (H : Energy (Bits Λ)) (i : I ⊆ Λ) :=
  generator H (fun k => localOp i (onsite I k))

def atPoint (H : Energy (Bits Λ)) (x : Site d) : Generator (Bits Λ) :=
  if a : x ∈ Λ then ∑ b : Axis, CKG.single H (onsite Λ (⟨x,a⟩,b)) else 0

lemma section_sum (H : Energy (Bits Λ)) (i : I ⊆ Λ) :
    sectionOp H i = ∑ x ∈ I, atPoint H x := by
  rw [sectionOp,generator,Fintype.sum_prod_type,← Finset.sum_coe_sort I]
  refine sum_congr rfl fun x _ => ?_
  rw [atPoint,dif_pos (i x.property)]
  exact sum_congr rfl fun b _ => by rw [Twin.local_site]

lemma dynamics_sum (H : Energy (Bits Λ)) (i : I ⊆ Λ) :
    dynamics H = sectionOp H i + sectionOp H (sdiff_subset : Λ \ I ⊆ Λ) := by
  rw [section_sum,section_sum,add_comm,sum_sdiff i]
  rw [dynamics,generator,Fintype.sum_prod_type,← Finset.sum_coe_sort Λ]
  refine sum_congr rfl fun x _ => ?_
  rw [atPoint,dif_pos x.property]

lemma section_prod (h : Acts (localOp i) G H) (q : Disjoint I U)
    (X : Op (Bits I)) (Y : Op (Bits U)) :
    sectionOp H i (localOp i X * localOp j Y) =
    localOp i (dynamics G X) * localOp j Y := by
  rw [sectionOp,dynamics,generator_apply,generator_apply,map_sum,Matrix.sum_mul]
  exact sum_congr rfl fun k _ => h.slot (onsite_norm I k).le
    (fun Z => (localOp_disjoint i j q Z Y).symm) X

lemma prod_section (h : Acts (localOp j) J H) (q : Disjoint I U)
    (X : Op (Bits I)) (Y : Op (Bits U)) :
    sectionOp H j (localOp i X * localOp j Y) =
    localOp i X * localOp j (dynamics J Y) := by
  rw [(localOp_disjoint i j q _ _).eq,section_prod h q.symm,(localOp_disjoint i j q _ _).eq]

end Magnets.Islands
