import Gibbs.Copy.Reduction

/-! # A trace norm bound for the full physical and copied subsystem -/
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

lemma one_entry (m : Mix Z σ Q ε) (b : Copies Z σ Q S ε β)
    (k : 0 ≤ β) (i : S ⊆ Λ) (L : Op (Bits Λ × Bits S)) (u v : Bits S) :
    ‖probe Z (blockMap u v L) (localOp i (Matrix.single v u 1)) -
      probe (Q.eval sqrt) (blockMap u v L) (localOp i (Matrix.single v u 1))‖ ≤
      (4:ℝ)^S.card * ((β+2*ε)*‖L‖) := by
  have a := m.pos
  apply (patch m b k i _ (Supported.of_local i _)).trans
  apply (mul_le_of_le_one_right (by positivity)
    ((embed_norm _ _).trans (single_norm v u))).trans
  gcongr
  exact block_norm _ _ _

lemma sum_two {α : Type} [Fintype α] {f g : α → α → ℂ}
    (k : ∀ i j, ‖f i j-g i j‖ ≤ C) :
    ‖(∑ i, ∑ j, f i j)-(∑ i, ∑ j, g i j)‖ ≤ (Fintype.card α:ℝ)^2*C := by
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ _i : α, ∑ _j : α, C := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      rw [←sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => k i j)
    _ = _ := by rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

theorem distance (m : Mix Z σ Q ε) (b : Copies Z σ Q S ε β)
    (k : 0 ≤ β) (i : S ⊆ Λ) :
    Within (part Z m.norm (localOp i)) (canonical Q (localOp i)) ((16:ℝ)^S.card*(β+2*ε)) := by
  rw [Within,←State.tests_iff]
  intro L
  rw [←part_vector m.norm _ L,←canonical_vector _ _ L,act_sum,act_sum]
  apply (sum_two (fun u v => one_entry m b k i L u v)).trans_eq
  rw [card_bits,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,mul_comm S.card,pow_mul,
    ←mul_assoc,←mul_pow,←mul_assoc]
  norm_num

lemma canonical_distance (x : Double.Within ρ τ δ) (e : Op ι →⋆ₐ[ℂ] Op μ) [Nonempty ι] :
    Within (canonical ρ e) (canonical τ e) (2 * sqrt δ) :=
  (vector_distance (canonical_vector ρ e) (canonical_vector τ e)).trans
    (mul_le_mul_of_nonneg_left x.root zero_le_two)

end Copy
end Gibbs
