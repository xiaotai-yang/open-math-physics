import Gibbs.Transport.Term
import Gibbs.Transport.Information

/-! # Counting crossings by their interior endpoints -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
def Edge (Λ I : Region d) (R : ℕ) (V : Region d) : Prop :=
  ∀ x ∈ I, ∀ y ∈ Λ, y ∉ I → Near R x y → x ∈ V

lemma endpoints (h : X ∈ crossing Λ I) :
    ∃ x ∈ X, x ∈ I ∧ ∃ y ∈ X, y ∉ I := by
  obtain ⟨u,b⟩ := mem_sdiff.mp h
  obtain ⟨n,s⟩ := mem_supports.mp u
  obtain ⟨x,v,k⟩ := not_disjoint_iff.mp (show ¬ Disjoint X I from
    fun p => b (mem_union_right _ (mem_supports.mpr ⟨n,subset_sdiff.mpr ⟨s,p⟩⟩)))
  exact ⟨x,v,k,not_subset.mp (fun e => b (mem_union_left _ (mem_supports.mpr ⟨n,e⟩)))⟩

lemma Edge.budget {D : Interaction d} (p : Edge Λ I R V) (v : V ⊆ Λ)
    (r : RangeOn Λ D R) (s : Incident Λ D a) :
    cutMass Λ I D ≤ a * V.card := by
  let g := fun X : Region d => ¬Disjoint X V
  have e : cutMass Λ I D = ∑ X ∈ (crossing Λ I).filter g, ‖D X‖ := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro X h b
    by_cases t : D X = 0
    · rw [t,norm_zero]
    have k := (mem_sdiff.mp h).1
    obtain ⟨x,u,m,y,w,n⟩ := endpoints h
    exact (b (mem_filter.mpr ⟨h,not_disjoint_iff.mpr
      ⟨x,u,p x m y ((mem_supports.mp k).2 w) n (r X k t x u y w)⟩⟩)).elim
  rw [e]
  exact s.budget v _ ((filter_subset _ _).trans sdiff_subset) (fun _ h => (mem_filter.mp h).2)

def Safe (j : I ⊆ H.sites) (ρ : State H.Space) (T : Generator (Bits I))
    (R : ℕ) (Z : Region d) (δ : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ H.sites, y ∉ I → Near R x y → x ∉ Z →
    ∃ U, hood I {x} R ⊆ U ∧ Precise (H := H) j ρ T U δ

end Gibbs.Transport
