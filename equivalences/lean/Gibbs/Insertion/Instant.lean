import Gibbs.Insertion.Horizontal

/-! # An instantaneous derivative estimate, including disconnected supports -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



lemma Bound.guarded (o : Bound F s K b) (m : 0 ≤ K) (p : 0 ≤ b) (q : b ≤ 2)
    (u : X ⊆ Λ) (R : ℕ) (J : ℝ) :
    Guard F X R J J (K*exp (b*size Λ X s)) 0 := by
  intro Y i A h
  have t : b*size Λ (X ∪ Y) s ≤ b*size Λ X s + 2*Y.card := by
    have v := mul_le_mul_of_nonneg_left (size_add Λ X Y s) p
    rw [mul_add] at v
    exact v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)))
  rw [penalty,mul_zero,add_zero,mul_assoc K (exp (b*size Λ X s)),←exp_add]
  exact (o _ (union_subset u i) A h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr t) m) (norm_nonneg _))

lemma Control.instant (g : Control H n R J ε ρ)
    (o : Bound F s K b) (m : 0 ≤ K) (p : 0 ≤ b) (q : b ≤ 2)
    (i : X ⊆ Λ) (h : Supported X A) :
    ‖F (brack H A)‖ ≤ K*exp (b*size Λ X s)*‖A‖*(4*multiplier d R*J*X.card) := by
  obtain ⟨V,w,r,e⟩ := g.full
  have y : Residual Λ X V R J J :=
    ⟨g.nonneg,g.nonneg,r,e,0,by simp,e.restrict hood_sub⟩
  have u := (o.guarded m p q i R J).rate (A := A) (by positivity) (empty_subset Λ)
    (by simpa using h) y r e le_rfl g.short.pos.le g.short (z := 0)
    (by rw [norm_zero]; exact g.short.pos.le)
  rw [run_zero,←w,penalty,mul_zero,add_zero,card_empty,Nat.cast_zero,mul_zero,exp_zero,one_mul,
    cost,card_empty,Nat.cast_zero,mul_zero,add_zero] at u
  exact u.trans (le_of_eq (by ring))

end Gibbs.Insertion

