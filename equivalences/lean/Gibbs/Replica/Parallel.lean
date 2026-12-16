import Gibbs.Recovery.Layer

/-! # Two commuting sets of Pauli terms between common end systems -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [DecidableEq τ]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b : Spin τ j f}

def Separate (a b : Spin τ j f) : Prop := ∀ i l, Commute (a.Q i) (b.Q l)

/-- The unrestricted terms at either end may couple the two replicas. -/
def parallel (q : Separate a b) : Spin (τ ⊕ τ) j f where
  Q := Sum.elim a.Q b.Q
  unit := Sum.rec a.unit b.unit
  herm := Sum.rec a.herm b.herm
  normA := Sum.rec a.normA b.normA
  normB := Sum.rec a.normB b.normB
  cost := Sum.elim a.cost b.cost
  pos := Sum.rec a.pos b.pos
  near := a.near.disjSum b.near
  far := a.far.disjSum b.far
  avoids := by
    rintro (i|i) h
    · exact a.avoids i (mt inl_mem_disjSum.mpr h)
    · exact b.avoids i (mt inr_mem_disjSum.mpr h)
  contained := by
    rintro (i|i) h
    · exact a.contained i (mt inl_mem_disjSum.mpr h)
    · exact b.contained i (mt inr_mem_disjSum.mpr h)
  flips := Sum.elim (fun i => (a.flips i).disjSum ∅) (fun i => (∅:Finset τ).disjSum (b.flips i))
  sign := by
    rintro (i|i) (l|l)
    · simpa only [Sum.elim_inl,inl_mem_disjSum] using a.sign i l
    · simp only [Sum.elim_inl,Sum.elim_inr,inr_mem_disjSum,notMem_empty,if_false]
      exact turn_trivial (a.unit i) (q i l)
    · simp only [Sum.elim_inl,Sum.elim_inr,inl_mem_disjSum,notMem_empty,if_false]
      exact turn_trivial (b.unit i) (q l i).symm
    · simpa only [Sum.elim_inr,inr_mem_disjSum] using b.sign i l

end Gibbs.Replica
