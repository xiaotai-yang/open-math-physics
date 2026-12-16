import Gibbs.Insertion.Improve

/-! # Single-insertion estimate, with no multiple-time maximum -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

theorem improve (b : 0 < M) (p : 0 < β) (j : 0 < ρ) (i : ρ ≤ 1/4)
    (m : 0 ≤ K) (w : 1 ≤ L) (x : 0 ≤ a) (y : Differentiable ℂ f)
    (h : Shifted f M β ρ K L) (s : Slope (fun t => f ↑t) M β K L)
    (e : ‖f 0‖ ≤ a*exp L) (d : ‖f (1/2)‖ ≤ a*exp L) (l : τ ∈ band) :
    ‖f τ‖ ≤ max (4*a) (ratioMax β ρ*K)*exp (height M β (rim τ)*L) := by
  rcases le_total M⁻¹ (rim τ) with u|u
  · apply (interior b p j i m w y h l u).trans
    rw [←mul_assoc]
    have q : exp (-spread β ρ) ≤ ratioMax β ρ := le_max_right _ _
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right q m).trans
      (le_max_right _ _)) (exp_pos _).le
  · have o := endpoint s b p m w l u (by simpa using e) (by push_cast; exact d)
    have c := height_one b p (rim_range l).1
    have v := exp_le_exp.mpr (le_mul_of_one_le_left (zero_le_one.trans w) c)
    have r : a+K/2 ≤ max (4*a) (ratioMax β ρ*K) := by
      have t := mul_le_mul_of_nonneg_right (show 3/4 ≤ ratioMax β ρ from le_max_left _ _) m
      rcases le_total K (4*a) with k|k
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    apply o.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right r (exp_pos _).le)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left v x) le_rfl

end Gibbs.Insertion

