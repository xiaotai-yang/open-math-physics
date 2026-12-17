import Magnets.Ring.Improve

/-! # Exponential truncation dominates all errors accumulated at larger radii -/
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

def accumulate (M b : ℝ) (j : ℕ) := (240*M^6)^j * (M*b)

lemma accumulate_step {y h : ℝ} (q : 1 ≤ M) (w : 0 ≤ y) (v : y ≤ M)
    (g : 0 ≤ h) (e : 0 ≤ u) (k : u ≤ h) (l : ℕ) :
    120*y^6*(accumulate M h l + y*u) ≤ accumulate M h (l+1) := by
  have a : 1 ≤ 240*M^6 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ q)
  have i : y*u ≤ accumulate M h l :=
    (mul_le_mul v k e (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ a))
  have b : 0 ≤ accumulate M h l := (mul_nonneg w e).trans i
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w v 6)
    (by norm_num : (0:ℝ) ≤ 120)) (add_le_add le_rfl i) (by positivity) (by positivity)).trans
  unfold accumulate
  rw [pow_succ];exact le_of_eq (by ring)

lemma quadratic_absorb (C : ℝ) (p : 0 < α) :
    ∀ᶠ m : ℕ in atTop, C*m^2 ≤ α*(6:ℝ)^m := by
  have q := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 6)
  have t := (q.const_mul C).eventually_le_const (show C*0 < α by simpa)
  filter_upwards [t] with m g
  rwa [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < 6^m)] at g

lemma accumulated_tail {A B : ℝ} (x : 1 ≤ A) (y : 1 ≤ B) (p : 0 < α)
    (g : 0 < θ) (h : θ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, accumulate (A*B^m) (exp (-α*6^m)) m ≤ θ^m := by
  let T := log 240+7*log A+7*log B-log θ
  have a := Real.log_nonneg x
  have b := Real.log_nonneg y
  have c := Real.log_nonpos g.le h
  have f := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 240)
  filter_upwards [quadratic_absorb T p,eventually_ge_atTop 1] with m v r
  have u : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr r
  have t : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  unfold accumulate
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity)
    (by positivity),log_exp,log_pow,log_mul (by positivity) (by positivity),log_pow]
  push_cast
  unfold T at v
  linarith only [v,mul_le_mul_of_nonneg_right t f,
    mul_le_mul_of_nonneg_right t a,mul_le_mul_of_nonneg_right (u.trans t) a,
    mul_le_mul_of_nonneg_right t b,mul_le_mul_of_nonpos_right t c]

end Magnets.Ward
