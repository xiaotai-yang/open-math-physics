import Gibbs.Sandwich.Collapse

/-! # A local compression coincides with the full partial expectation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}


lemma corner_exists (v : Vacuum G) (h : Local (D.pair G) i L) :
    ∃ A, Patch.Slice (v.state Λ) L A ∧ Corner (v.successOn i) L A := by
  obtain ⟨Y,g⟩ := h
  have b : tensorOp (D.incl i) (G.incl i) Y = L := g
  rw [←b]
  clear g b
  change Op (D.V I × G.V I) at Y
  induction Y using tensor_induction with
  | zero =>
    rw [map_zero]
    exact ⟨0,fun _ => by simp,by simp [Corner]⟩
  | add X Y p q =>
    obtain ⟨A,x,j⟩ := p
    obtain ⟨B,y,l⟩ := q
    rw [map_add]
    exact ⟨A+B,fun H => by rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,x H,y H],
      summed j l⟩
  | tensor X Y =>
    rw [tensor_test]
    refine ⟨_,?_,in_tensor (collapse v i Y) (D.incl i X)⟩
    intro Z
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,←mul_kronecker_mul,trace_kronecker,mul_comm]
    rfl

lemma corner {v : Vacuum G} (h : Local (D.pair G) i L) (k : Patch.Slice (v.state Λ) L O) :
    Corner (v.successOn i) L O := by
  obtain ⟨A,u,t⟩ := corner_exists v h
  have : A = O := State.separates fun ρ => (u.mean ρ).trans (k.mean ρ).symm
  exact this ▸ t

end Gibbs.Sandwich
