import Gibbs.Insertion.Growth

/-! # The cost of a ball and the cost of enlarging an arbitrary set -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}

lemma size_ball (Λ : Region d) (z : Site d) (s L : ℕ) :
    size Λ (hood Λ {z} (L*s)) s ≤ (1+(L:ℝ))^d * 2 := by
  apply (size_hood Λ {z} (Nat.cast_nonneg L) (by rw [Nat.cast_mul])).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have u := size_bound (Λ := Λ) (X := {z}) (s := s)
    (a := (({z}:Region d).card : ℝ)) (fun r _ => vol_hood _ _ _)
  simpa [one_add_one_eq_two] using u

lemma expand_bound (d : ℕ) (p : 0 ≤ x) (q : x ≤ 1) :
    (1+x)^d ≤ 1+2^d*x := by
  suffices (1+x)^d ≤ 1+(2^d-1)*x by linarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x)
    have b := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right p q)
      (sub_nonneg.mpr (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := d)))
    nlinarith

lemma enlarge (Λ X : Region d) (y : 1 ≤ n) :
    size Λ (hood Λ X (n^2)) (n^4) ≤ (1+2^d/(n:ℝ)^2)*size Λ X (n^4) := by
  have j : (1:ℝ) ≤ n := Nat.one_le_cast.mpr y
  have t : ((n^2:ℕ):ℝ) ≤ (1/(n:ℝ)^2) * (n^4:ℕ) := by
    push_cast
    have h : (0:ℝ) < n := by linarith
    exact le_of_eq (by field_simp)
  have e := expand_bound d (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^2)
    (div_le_one_of_le₀ (one_le_pow₀ j) (by positivity))
  rw [←mul_div_assoc,mul_one] at e
  exact (size_hood Λ X (by positivity) t).trans (mul_le_mul_of_nonneg_right e (size_pos _ _ _).le)

end Gibbs.Insertion

