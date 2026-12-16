import Gibbs.Radical.Clock

/-! # From a weighted derivative bound to an endpoint estimate -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
open Set

lemma interval {f : ℝ → ℝ} (l : a ≤ b) (h : ContinuousOn f (Icc a b))
    (u : ∀ s ∈ Ioo a b, ∃ p, HasDerivAt f p s ∧ p ≤ 0) :
    f b ≤ f a := by
  have m : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) h
    · rw [interior_Icc]
      intro s hs
      obtain ⟨p,t,-⟩ := u s hs
      exact t.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨p,t,v⟩ := u s hs
      exact t.deriv.trans_le v
  exact m (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l

lemma inside (e : 0 < ε) (h : s ∈ Ioo ε (1-ε))
    (b : 2*s*(1-s)*p^2 ≤ -4*q) :
    p + 2/ε^2*q - ε ≤ 0 := by
  have t : ε ≤ 2*s*(1-s) := by
    nlinarith [h.1,h.2,mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  have w := (mul_le_mul_of_nonneg_right t (sq_nonneg p)).trans b
  field_simp
  linarith [mul_nonneg e.le (sq_nonneg (p-ε)),pow_pos e 3]

structure Controlled (F H : ℝ → ℝ) : Prop where
  f : ContinuousOn F (Icc 0 1)
  h : ContinuousOn H (Icc 0 1)
  deriv : ∀ s ∈ Ioo (0:ℝ) 1, ∃ p q, HasDerivAt F p s ∧ HasDerivAt H q s ∧
    p ≤ 8 ∧ q ≤ 0 ∧ 2*s*(1-s)*p^2 ≤ -4*q

variable {F H : ℝ → ℝ}

lemma Controlled.loss (k : Controlled F H) (l : a ≤ b) (u : 0 ≤ a) (v : b ≤ 1) :
    H b ≤ H a := by
  apply interval l (k.h.mono (Icc_subset_Icc u v))
  intro s h
  obtain ⟨p,q,_,z,_,r,_⟩ := k.deriv s (Ioo_subset_Ioo u v h)
  exact ⟨q,z,r⟩

lemma Controlled.tail (k : Controlled F H) (l : a ≤ b) (u : 0 ≤ a) (v : b ≤ 1) :
    F b - 8*b ≤ F a - 8*a := by
  apply interval (f := fun x => F x - 8*x) l
    ((k.f.mono (Icc_subset_Icc u v)).sub (continuousOn_const.mul (continuousOn_id' _)))
  intro s h
  obtain ⟨p,_,z,_,r,_⟩ := k.deriv s (Ioo_subset_Ioo u v h)
  exact ⟨_, z.sub ((hasDerivAt_id' s).const_mul 8),by simpa using sub_nonpos.mpr r⟩

end Gibbs.Radical
