import Magnets.Current.Bonds

/-!
# Telescoping increments of symmetric approximants

The zeroth approximation is the zero matrix. Thus there is a single
increment estimate, also at the innermost scale.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}

lemma spinVector_zero (Λ : Region 2) : SpinVector (0 : Axis → Op (Bits Λ)) where
  same a := turn_zeroR _
  other _ := by simp [turn]
  herm _ := conjTranspose_zero

structure Shell (F : Axis → Op (Bits Λ)) (x : Site 2) (R : ℕ) (L α : ℝ) where
  fig : ℕ → Axis → Op (Bits Λ)
  positive : 0 < α
  large : 0 < L
  zero : fig 0 = 0
  vector : ∀ k, SpinVector (fig k)
  keeps : ∀ k a, Supported (ball x (R+k)) (fig k a)
  step : ∀ k a, Supported (ball x (R+k)) (fig (k+1) a)
  error : ∀ k a, ‖F a - fig k a‖ ≤ L * exp (-α*k)

namespace Shell
variable (G : Shell F x R L α)
def piece (k : ℕ) := G.fig (k+1) - G.fig k

lemma sum (n : ℕ) (a : Axis) : ∑ k ∈ range n, G.piece k a = G.fig n a := by
  simpa only [G.zero,Pi.zero_apply,sub_zero] using sum_range_sub (fun k => G.fig k a) n

lemma polar (k : ℕ) : SpinVector (G.piece k) := (G.vector _).sub (G.vector _)

lemma support (k : ℕ) (a : Axis) : Supported (ball x (R+k)) (G.piece k a) :=
  (G.step k a).sub (G.keeps k a)

lemma size (k : ℕ) (a : Axis) : ‖G.piece k a‖ ≤ 2*L * exp (-α*k) := by
  have p := G.positive
  have l := G.large
  have y : exp (-α*((k+1:ℕ):ℝ)) ≤ exp (-α*k) := by
    rw [exp_le_exp];push_cast;linarith
  apply (norm_sub_le_norm_sub_add_norm_sub (G.fig (k+1) a) (F a) (G.fig k a)).trans
  rw [norm_sub_rev]
  linarith only [G.error k a,G.error (k+1) a,mul_le_mul_of_nonneg_left y l.le]

end Shell

lemma mk_shell (p : 0 < α) (q : 0 < L) (g : ∀ a, ‖F a‖ ≤ L)
    (h : ∀ k : ℕ, ∃ H : Axis → Op (Bits Λ), SpinVector H ∧
      ∀ a, Supported (ball x (R+k)) (H a) ∧
        ‖F a-H a‖ ≤ L * exp (-α*((k+1:ℕ):ℝ))) :
    Nonempty (Shell F x R L α) := by
  choose H v b using h
  let Z : ℕ → Axis → Op (Bits Λ) := fun k => Nat.casesOn k 0 H
  refine ⟨⟨Z,p,q,rfl,?_,?_,fun k a => (b k a).1,?_⟩⟩
  · rintro (_|k)
    · exact spinVector_zero Λ
    · exact v k
  · rintro (_|k) a
    · exact supported_zero _
    exact (b k a).1.weaken (fun y i => mem_ball.mpr ((mem_ball.mp i).mono (by omega)))
  rintro (_|k) a
  · simpa [Z] using g a
  exact (b k a).2

end Magnets.Ward
