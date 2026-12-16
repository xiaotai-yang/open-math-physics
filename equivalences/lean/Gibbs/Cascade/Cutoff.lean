import Gibbs.Cascade.TwoSided

/-! # Choosing the cutoff before choosing the cube -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cascade
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Sandwich Direct
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {A : Op μ} {F : Family d}
variable {W Y Z : Op (D.V Λ)} {N : ℕ}
  {f g : Op (D.V Λ) →⋆ₐ[ℂ] Op (D.V Λ)}

def rate (d m : ℕ) (C c : ℝ) :=
  profile d C c m * (1+((2*(2*m):ℕ):ℝ))^d

structure Cutoff (d N p : ℕ) (C c : ℝ) : Prop where
  big : 1 + Stack.width d ≤ N
  bound : ∀ m ≥ N, rate d m C c * (m:ℝ)^p ≤ 1

lemma Cutoff.one (h : Cutoff d N p C c) : 1 ≤ N := by have := h.big;omega

lemma Cutoff.price (h : Cutoff d N p C c) (i : N ≤ m)
    {x b : ℝ} (u : 0 ≤ x) (v : b ≤ rate d m C c * x) :
    b*(m:ℝ)^p ≤ x := by
  apply (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (m:ℝ)^p)).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left u (h.bound m i)

theorem cutoff (d p : ℕ) (a : 0 < C) (b : 0 < c) : ∃ N, Cutoff d N p C c := by
  obtain ⟨k,_,u⟩ := Contract.choose_cost d p a b
  refine ⟨k+(1+Stack.width d),⟨by omega,?_⟩⟩
  intro m h
  apply le_trans _ (u m (by omega))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold rate Interchange.decay Interchange.loss
  have := profile_pos d a c m
  exact le_add_of_nonneg_right (by positivity)

end Gibbs.Cascade
