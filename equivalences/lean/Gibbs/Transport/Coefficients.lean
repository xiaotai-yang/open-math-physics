import Gibbs.Transport.Move
import Gibbs.Recovery.Expansion

/-! # A Pauli expansion on just one side of a cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
/-- Only the interior support counts toward the number of coefficients. -/
theorem decompose (x : X ⊆ Λ) (v : Disjoint X Y) {A : Op (Bits Λ)}
    (h : Supported (X ∪ Y) A) :
    ∃ P B : Fin (4^X.card) → Op (Bits Λ),
      (∀ i, Letter X (P i)) ∧ (∀ i, Supported Y (B i)) ∧
      (∀ i, ‖B i‖ ≤ ‖A‖) ∧ A = ∑ i, P i * B i := by
  induction X using Finset.induction_on generalizing A with
  | empty =>
    rw [card_empty,pow_zero]
    rw [empty_union] at h
    exact ⟨fun _ => 1,fun _ => A,fun _ => ⟨.id,Matrix.isHermitian_one, Supported.one _⟩,
      fun _ => h,fun _ => le_rfl,by simp⟩
  | @insert i X hi ih =>
    let z : Λ := ⟨i,x (mem_insert_self _ _)⟩
    let C := fun j => twirl z (slot z j * A)
    obtain ⟨u,w⟩ := disjoint_insert_left.mp v
    have k : z.val ∉ X ∪ Y := notMem_union.mpr ⟨hi,u⟩
    rw [insert_union] at h
    have b (j) : Supported (X ∪ Y) (C j) ∧ ‖C j‖ ≤ ‖A‖ := split_piece k j h
    choose P B a m l t using fun j => ih ((subset_insert _ _).trans x) w (b j).1
    rw [card_insert_of_notMem hi,pow_succ']
    let e : Fin 4 × Fin (4^X.card) ≃ Fin (4 * 4^X.card) := finProdFinEquiv
    refine ⟨fun j => slot z (e.symm j).1 * P (e.symm j).1 (e.symm j).2,
      fun j => B (e.symm j).1 (e.symm j).2,fun _ => attach (x := z) hi _ (a _ _),
      fun _ => m _ _,fun _ => (l _ _).trans (b _).2,?_⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply Eq.trans (slots z A).symm
    refine sum_congr rfl fun j _ => ?_
    change slot z j * C j = _
    rw [t,Finset.mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc,Equiv.symm_apply_apply]

end Gibbs.Transport
