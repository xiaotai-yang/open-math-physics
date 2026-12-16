import Gibbs.LocalTest.Filter

/-! # Testing local energy on both sides of an arbitrary operator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}
variable {H N E : Op ι} {γ ρ : ℝ}

def EnergyBound (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (F : Op μ →L[ℂ] ℂ) (δ K ε : ℝ) (A : Op μ) : Prop :=
  ∀ (I : Region d) (i : I ⊆ Λ) (B : Op μ), Placed D f i B →
    ‖F (B*A)‖ ≤ ε*(K*cost δ I*‖B‖) ∧ ‖F (A*B)‖ ≤ ε*(K*cost δ I*‖B‖)

lemma inverse_cost (h : 0 < γ) (b : 0 ≤ δ) (k : 0 ≤ K) (e : 0 ≤ ε)
    (x : 2*ε ≤ γ*(δ/64)) (v : δ*S.card ≤ 1/2)
    (I : Region d) (g : 0 ≤ a) (u : r ≤ a*γ⁻¹) :
    ε * (K*cost δ (I ∪ S)*r) ≤ δ/64*(K*cost δ I*a) := by
  have y := cost_pos δ I
  have t := cost_pos δ (I ∪ S)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left u (show 0 ≤ K*cost δ (I ∪ S) by positivity)) e).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_union b v I) k)
    (show 0 ≤ a*γ⁻¹ by positivity)) e).trans
  have r₀ : 2*ε*γ⁻¹ ≤ δ/64 := by
    rw [←div_eq_mul_inv,div_le_iff₀ h,mul_comm (δ/64)]
    exact x
  apply le_trans _ (mul_le_mul_of_nonneg_right r₀ (by positivity))
  exact le_of_eq (by ring)

omit [DecidableEq μ] in
lemma projection_mul (p : Projection P) (q : Projection Q) (h : Commute P Q) :
    Projection (P*Q) :=
  ⟨by rw [Matrix.IsHermitian,conjTranspose_mul,p.herm.eq,q.herm.eq,h.eq],
    by rw [Matrix.mul_assoc,←Matrix.mul_assoc Q,←h.eq,Matrix.mul_assoc P Q Q,
      q.sq,←Matrix.mul_assoc,p.sq]⟩

end Gibbs.LocalTest
