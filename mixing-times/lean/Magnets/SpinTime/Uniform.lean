import Magnets.SpinTime.Real

/-! # Super-polynomial decay uniformly in the full thermal time interval -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}
open Filter
variable {m l : ℕ} {θ : ℝ}
variable {y₀ : Λ}

lemma small_tail (g : 0 < θ) (c : 0 < n) :
    ∀ᶠ m : ℕ in atTop, exp (-(1/2)*((n*36^m:ℕ):ℝ)) ≤ θ^m := by
  have h := quadratic_absorb |log θ| (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h,eventually_ge_atTop 1] with m p i
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  push_cast
  have u : (1:ℝ) ≤ m := Nat.one_le_cast.mpr i
  have w : (6:ℝ)^m ≤ n*(36:ℝ)^m :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr c))
  linarith only [w,p,mul_le_mul_of_nonneg_left (by nlinarith : (m:ℝ) ≤ (m:ℝ)^2)
    (abs_nonneg (log θ)),mul_le_mul_of_nonneg_right (neg_le_abs (log θ)) (Nat.cast_nonneg m)]

theorem imaginary_time (R : ℕ) (j₀ : 0 ≤ J) (t : 0 < θ) (v : θ ≤ 1) :
    ∃ (C : ℕ) (K : ℝ), 0 < C ∧ 0 < K ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ},
      Isotropic D R J E j → ∀ (x y : Λ), ¬ Near (C*36^m) x.val y.val →
      ∀ (a b : Axis) (s : ℝ), s ∈ Set.Icc (0:ℝ) 1 →
      ‖D.gibbs.mean (D.slide s (onsite Λ (y,b)) * onsite Λ (x,a))‖ ≤ K*θ^m := by
  obtain ⟨N,i,h⟩ := geometric R j₀ t v
  obtain ⟨C,c,l⟩ := real_time
  let d := 4*hamCost 2 R (strength 2 R J)
  refine ⟨2*N,(6+C)*exp (1+d^2),by positivity,by positivity,?_⟩
  filter_upwards [h,small_tail t i] with m p w
  intro Λ D E j k x y b0 a b s h'
  rw [mul_assoc] at b0
  have e := l k.speed (p k x a) ⟨by positivity,pow_le_one₀ t.le v⟩ b0 b
  have u := transfer D (onsite_hermitian _ _) (onsite_hermitian _ _)
    (by positivity) e h'
  apply u.trans
  change _*exp (1+d^2) ≤ _
  rw [mul_right_comm (6+C),add_mul 6]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left w c.le)) (exp_nonneg _)

end Magnets.Ward
