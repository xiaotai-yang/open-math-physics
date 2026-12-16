import Gibbs.Triple.Translated

/-! # An exact second copy prepares the auxiliary expectation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

def view (ξ : State (μ × κ)) (U X : Op (μ × κ)) :=
  reset (other μ κ) ξ (back (other μ κ U) (active μ κ X))

lemma view_tensor (ξ : State (μ × κ)) (U : Op (μ × κ)) (A : Op μ) (B : Op κ) :
    view ξ U (A ⊗ₖ B) = ξ.mean (back U (rightOp μ κ B)) • data μ κ A := by
  rw [view,exchanged,back_right _ (lr _ _ _ _).symm,back_map,reset_product _ _ _ (lr _ _ A)]

lemma view_true {ξ : State (μ × κ)} (p : Rotation.act U ξ.mat = ρ.mat ⊗ₖ τ.mat)
    (X : Op (μ × κ)) :
    ∃ B, (∀ σ : State μ, σ.mean B = (σ.prod τ).mean X) ∧ view ξ U X = data μ κ B := by
  induction X using tensor_induction with
  | zero => exact ⟨0,fun _ => by simp,by simp [view,back,reset]⟩
  | add X Y a b =>
    obtain ⟨A,k,x⟩ := a
    obtain ⟨B,l,y⟩ := b
    refine ⟨A+B,fun σ => by rw [State.mean_add,k,l,State.mean_add],?_⟩
    rw [map_add,←x,←y,view,view,view,map_add,back,Matrix.mul_add,Matrix.add_mul,reset_add]
    rfl
  | tensor A B =>
    refine ⟨τ.mean B • A,fun σ => by rw [State.mean_smul,State.prod_mean,mul_comm],?_⟩
    have q : ξ.mean (back U (rightOp μ κ B)) = τ.mean B := by
      calc
        _ = (ρ.prod τ).mean (rightOp μ κ B) := by
          rw [State.mean,State.mean,back,State.prod_mat,←p,Rotation.act]
          rw [←Matrix.mul_assoc,trace_mul_comm _ U]
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [right_test,State.prod_mean,State.mean_one,one_mul]
    rw [view_tensor,q,map_smul]

lemma view_eq {ξ : State (μ × κ)} (p : Rotation.act U ξ.mat = ρ.mat ⊗ₖ τ.mat)
    (h : Patch.Slice τ X A) : view ξ U X = data μ κ A := by
  obtain ⟨B,b,e⟩ := view_true p X
  rw [e,show B = A from State.separates fun s => (b s).trans (h.mean s).symm]

end Gibbs.Triple
