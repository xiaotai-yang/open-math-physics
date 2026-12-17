import Magnets.Islands.Blocks

/-! # Tensor factorization of the exact CKG evolution -/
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

lemma evolution_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {L M : X →L[ℂ] X} (c : Commute L M) (t : ℝ) :
    evolution (L+M) t = evolution L t * evolution M t := by
  unfold evolution
  rw [smul_add]
  letI := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  exact NormedSpace.exp_add_of_commute ((c.smul_left _).smul_right _)

lemma flow_additive {L M : Generator μ} (c : Commute L M) (t : ℝ) :
    flow (L+M) t = flow L t * flow M t := evolution_sum c t

lemma section_flow (h : Acts (localOp i) G H) (q : Disjoint I U)
    (X : Op (Bits I)) (Y : Op (Bits U)) (t : ℝ) :
    flow (sectionOp H i) t (localOp i X * localOp j Y) =
      localOp i (flow (dynamics G) t X) * localOp j Y := by
  let T := ((LinearMap.mulRight ℂ (localOp j Y)).comp
    (localOp i).toAlgHom.toLinearMap).toContinuousLinearMap
  have k (A) : T (dynamics G A) = sectionOp H i (T A) :=
    (section_prod h q A Y).symm
  exact (follows T k t X).symm

lemma flow_section (h : Acts (localOp j) J H) (q : Disjoint I U)
    (X : Op (Bits I)) (Y : Op (Bits U)) (t : ℝ) :
    flow (sectionOp H j) t (localOp i X * localOp j Y) =
      localOp i X * localOp j (flow (dynamics J) t Y) := by
  rw [(localOp_disjoint i j q _ _).eq,section_flow h q.symm,(localOp_disjoint i j q _ _).eq]

variable {F : Energy (Bits (Λ \ I))}

lemma pair_flow (a : Acts (localOp i) G H) (b : Acts (localOp sdiff_subset) F H)
    (X : Op (Bits I)) (Y : Op (Bits (Λ \ I))) (t : ℝ) :
    flow (dynamics H) t (localOp i X * localOp sdiff_subset Y) =
    localOp i (flow (dynamics G) t X) * localOp sdiff_subset (flow (dynamics F) t Y) := by
  let j := (sdiff_subset : Λ \ I ⊆ Λ)
  have q : Disjoint I (Λ \ I) := sdiff_disjoint.symm
  have c : Commute (sectionOp H i) (sectionOp H j) := by
    apply ContinuousLinearMap.ext
    intro A
    refine split_induction i A _ _ fun B C => ?_
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,prod_section b q,
      section_prod a q,section_prod a q,prod_section b q]
  rw [dynamics_sum H i,flow_additive c,ContinuousLinearMap.mul_apply,flow_section b q,
    section_flow a q]

end Magnets.Islands
