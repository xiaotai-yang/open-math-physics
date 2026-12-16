import Gibbs.Response.Kernel

/-! # Uniform extensive variance for all fixed-window fields -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]
variable {x y : Site d} {U V : Region d} {i : I ⊆ Λ}
variable {Y : Fields Λ I ℓ}

omit [Nonempty μ] in
lemma expand (ρ : State μ) {α : Type} [Fintype α] (U : α → Op μ) :
    covariance ρ (∑ i, U i) (∑ i, U i) = ∑ i, ∑ j, covariance ρ (U i) (U j) := by
  conv => rhs; rw [sum_comm]
  simp only [covariance,Finset.sum_mul,Finset.mul_sum,State.mean,trace_sum,
    Finset.sum_sub_distrib]

def Extensive (F : Family d) (ℓ : ℕ) (C : ℝ) :=
  ∀ H ∈ F, ∀ (I : Region d), I ⊆ H.sites → ∀ Y : Fields H.sites I ℓ,
    (∀ x, ‖Y x‖ ≤ 1) →
      ‖covariance H.target (combined Y) (combined Y)‖ ≤ C * I.card

theorem extensive (h : Clusters F) (ℓ : ℕ) :
    ∃ W, 0 < W ∧ Extensive F ℓ W := by
  obtain ⟨C,c,p,q,g⟩ := Separation.covariant h
  obtain ⟨K,u,v⟩ := decay_sum d q
  have z := envelope_pos d ℓ p c
  refine ⟨envelope d ℓ C c * K,by positivity,?_⟩
  intro H m I i Y w
  rw [combined,expand]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x : I, envelope d ℓ C c * K := by
      refine sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun y _ => kernel g p q m (i x.prop) (w x) (w y)).trans ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ z.le
      have a := v (singleton_nonempty x.val) I
      rw [card_singleton,Nat.cast_one,mul_one] at a
      simpa only [← sum_attach I,attach_eq_univ] using a
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm]

end Gibbs.Response
