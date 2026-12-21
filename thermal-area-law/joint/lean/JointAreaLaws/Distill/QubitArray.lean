import JointAreaLaws.Distill.Chain
import JointAreaLaws.Distill.Qubits
import JointAreaLaws.Distill.Boundary

/-! One cut in a qubit array, with arbitrary transverse dimensions. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

open Lower.Tape

/-- All sites are qubits, the midpoint cut is transverse to the first axis,
and the remaining axes have the prescribed side lengths wᵢ+1. -/
def Slab {D : ℕ} (w : Fin D → ℕ) (Γ : Box (D+1) 2) (A : Γ.Region) : Prop :=
  (∀ x,Γ.spin x=1) ∧ (∀ i,Γ.side i.succ = w i) ∧
  (∃ k : ℕ,0 < k ∧ 2*k = Γ.side 0+1 ∧ ∀ x,x ∈ A ↔ (x 0).val < k) ∧
  Γ.boundary A = ∏ i,(w i+1)

theorem qubit_chain (b : ℝ) (hb : threshold ≤ b) :
    ∃ (Λ : Box 1 2) (H : Λ.Local 20 b) (l : ℕ),
      (∀ x,Λ.spin x=1) ∧ 0 < l ∧ 2*l = Λ.length ∧
      Supply (Λ.onCut (Λ.initial l) H.σ).mat (lineRate b (1/100000000000000000000)) := by
  obtain ⟨Γ,G,k,⟨W,hw⟩,he,h⟩ := chain_supply b hb
  have hi := W.internal he
  refine ⟨W.qubits,W.tiles.replicate G W.diameter,W.start k,fun _ => rfl,
    hi.1,?_,W.qubit_supply G k h⟩
  change 2*W.start k=W.total-1+1
  rw [hw,Nat.sub_add_cancel W.total_pos]

theorem slab {D : ℕ} (w : Fin D → ℕ) {Λ : Box 1 2} (h : ∀ x,Λ.spin x=1)
    {l : ℕ} (hl : 0 < l) (hu : 2*l = Λ.length) :
    Slab w (Grid.grid Λ w) ((Grid.rows Λ w).allRows (Λ.initial l)) := by
  refine ⟨fun _ => h _,fun _ => rfl,⟨l,hl,hu,?_⟩,?_⟩
  · intro x
    simp only [Tiling.mem_all,Box.initial,mem_filter,mem_univ,true_and,Grid.rows,Grid.lengthwise]
  rw [Grid.boundary,Box.initial_boundary _ hl (by omega),mul_one,Grid.row_count]

/-- Dimensionless Hamiltonian K = β H. This is a constructive lower
bound on the output rate for every sufficiently large real b. -/
theorem array_supply {D : ℕ} (w : Fin D → ℕ) (b : ℝ) (hb : threshold ≤ b) :
    ∃ (Λ : Box (D+1) 2) (H : Λ.Local 20 b) (A : Λ.Region),Slab w Λ A ∧
      Supply (Λ.onCut A H.σ).mat (Λ.boundary A * lineRate b (1/100000000000000000000)) := by
  obtain ⟨Λ,H,l,h,hl,hu,hs⟩ := qubit_chain b hb
  let K := Grid.rows Λ w
  refine ⟨Grid.grid Λ w,K.replicate H (Grid.range _ _ 20),K.allRows (Λ.initial l),
    slab w h hl hu,?_⟩
  rw [Grid.boundary,Box.initial_boundary _ hl (by omega),mul_one]
  exact K.supply H _ _ hs

theorem array_achieves {D : ℕ} (w : Fin D → ℕ) (b : ℝ) (hb : threshold ≤ b) :
    ∃ (Λ : Box (D+1) 2) (H : Λ.Local 20 b) (A : Λ.Region),Slab w Λ A ∧
      Achieves (Λ.onCut A H.σ).mat (Λ.boundary A * lineRate b (1/100000000000000000000)) := by
  obtain ⟨Λ,H,A,h,hs⟩ := array_supply w b hb
  exact ⟨Λ,H,A,h,hs.achieves⟩

end JointAreaLaws.Distill
