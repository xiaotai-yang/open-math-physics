import Gibbs.Response.Step

/-! # Finite subdivisions remove the smallness condition on the whole sum -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]

structure Segment (L : ℝ → Energy μ) (A : Op μ) (W t : ℝ) : Prop where
  herm : A.IsHermitian
  pos : 0 < t
  line : ∀ x y : ℝ, (L x).mat - (L y).mat = ((y-x:ℝ):ℂ) • A
  variance : ∀ x, 0 ≤ x → x ≤ t → ‖covariance (L x).gibbs A A‖ ≤ W

variable {L : ℝ → Energy μ}

lemma Segment.part (p : Segment L A W t) (h : 0 ≤ u) (s : 8*u*‖A‖ ≤ 1)
    (n : ℕ) (r : n*u ≤ t) :
    ‖(L (n*u)).gibbs.mean A - (L 0).gibbs.mean A‖ ≤ 4*(n*u)*W := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at r ⊢
    have f : (L (k*u)).mat - (L (k*u+u)).mat = (u:ℂ) • A := by
      rw [p.line]
      simp
    have w : k*u ≤ t := by linarith
    have g := step _ _ f p.herm h s (p.variance _ (by positivity) r)
      (p.variance _ (by positivity) w)
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((L (k*u)).gibbs.mean A) _).trans
      ((add_le_add g (ih w)).trans_eq (by ring))

theorem Segment.increase (p : Segment L A W t) :
    ‖(L t).gibbs.mean A - (L 0).gibbs.mean A‖ ≤ 4*t*W := by
  have b := p.pos
  obtain ⟨n,q⟩ := exists_nat_gt (8*t*‖A‖)
  have g : (0:ℝ) < n := lt_of_le_of_lt (by positivity) q
  have y : 8*(t/n)*‖A‖ ≤ 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact (div_le_one g).mpr q.le
  have z := mul_div_cancel₀ t g.ne'
  simpa only [z] using p.part (by positivity) y n z.le

end Gibbs.Response
