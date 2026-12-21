import ThermalSeparability.Small.Local

/-! Recover the trace-norm formulation of the small-reference
estimate. The reference may have any finite dimension meeting the two
displayed bounds, and the memory marginal may have a kernel. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)


theorem partial_bound {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    {σ : State (Y × E)} {ε : ℝ} (h : Estimate X σ ε)
    (ν : State (X × Y × E)) (hs : (right ν).mat = σ.mat) :
    trNorm (ptRight (pairLeft ν).mat) ≤ 1+ε := by
  letI := nonempty_state (pairLeft ν)
  obtain ⟨M,hM,hm,k⟩ := trace_witness (ptRight_herm (pairLeft ν).psd.1)
  have hT : HermTest Mᵀ := ⟨hM.transpose,(op_transpose _).trans_le hm⟩
  have v := h _ hT ν.mat ν.psd ((right_mat ν).symm.trans hs).le
  have e : pt (extend X Y E Mᵀ) = extend X Y E (ptRight M) := rfl
  rw [e,eval_mean,extend_mean,State.trace_mat,Complex.one_re,State.mean,trace_mul_comm] at v
  rw [←k]
  change (trace (M*ptRight (pairLeft ν).mat)).re ≤ _
  rwa [pt_trace]

theorem small_reference (hp : ρ.Faithful) (h : Disjoint A G) (loc : LocalMotion ρ C G T ξ)
    (ht : 1 ≤ T) (hL : 0 ≤ L) (hg : Analysis.guard T L ≤ 1)
    {X : Type} [Fintype X] [DecidableEq X] (hd : (Fintype.card X:ℝ)^2 ≤ exp L)
    (hk : (Fintype.card X:ℝ)^2*ξ ≤ exp (-2*T))
    (ν : State (X × Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G))
    (hs : (right ν).mat = (right (memory ρ h g)).mat) :
    trNorm (ptRight (pairLeft ν).mat) ≤ 1+surcharge T L := by
  letI := (nonempty_state ν).map Prod.fst
  exact partial_bound (estimate (sample_path g hp loc) (purifies ρ h g)
    (start g hp) ht hL hg hd hk) ν hs

end ThermalSeparability.Small
