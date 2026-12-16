import Gibbs.Copy.Compare

/-! # Extension from Pauli products to the full patch algebra -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
open Double Recovery Regularization
namespace Copy

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {β : ℝ}
variable {d : ℕ} {Λ S : Region d} {Z L P : Op (Bits Λ)}
  {Q σ : State (Bits Λ)}

lemma span (i : S ⊆ Λ) (p : Supported S P) (F : Op (Bits Λ) →ₗ[ℂ] ℂ)
    (b : 0 ≤ β) (u : ∀ A, Product Λ S A → ‖F A‖ ≤ β) :
    ‖F P‖ ≤ (4:ℝ)^S.card * β * ‖P‖ := by
  induction S using Finset.induction_on generalizing F P with
  | empty =>
    obtain ⟨z,h⟩ := p.scalar
    rw [card_empty,pow_zero,one_mul,h,map_smul,smul_eq_mul,norm_mul,norm_smul,
      norm_one,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (u 1 .nil) (norm_nonneg _)
  | @insert a S ha ih =>
    let x : Λ := ⟨a,i (mem_insert_self _ _)⟩
    let c := (4:ℝ)^S.card * β
    calc
      _ ≤ ∑ j : Fin 4, c * ‖P‖ := by
        have w := congrArg (fun U => ‖F U‖) (slots x P).symm
        dsimp only at w
        rw [w,map_sum]
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro j _
        obtain ⟨z,r⟩ := split_piece (x := x) ha j p
        have y := ih ((subset_insert _ _).trans i) z
          (F.comp (LinearMap.mulLeft ℂ (slot x j))) (fun B k => u _ (.cons x ha j k))
        exact y.trans (mul_le_mul_of_nonneg_left r (by positivity))
      _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,card_insert_of_notMem ha,
          pow_succ]
        unfold c
        push_cast
        ring

lemma patch (m : Mix Z σ Q ε) (b : Copies Z σ Q S ε β) (k : 0 ≤ β) (i : S ⊆ Λ)
    (B : Op (Bits Λ)) (p : Supported S P) :
    ‖probe Z B P - probe (Q.eval sqrt) B P‖ ≤
      (4:ℝ)^S.card * ((β+2*ε)*‖B‖) * ‖P‖ := by
  have e := m.pos
  exact span i p (probe Z B - probe (Q.eval sqrt) B) (by positivity)
    (fun U u => pauli m u.letter.word.unitary (b U u) B)

end Copy
end Gibbs
