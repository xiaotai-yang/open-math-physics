import Gibbs.Nearest.Vacuum

/-! # Simultaneous control of the displacement and the support of every coefficient -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Nearest
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}


lemma small_inside (h : Tiny D x (p+q) a A) (z : A * (v.state Λ).mat = 0)
    (l : Earlier x y Λ I) (g : n ≤ Weight.sep x y+3) :
    ‖A * pass v Λ I‖ * (n:ℝ)^p ≤ factor (p+q) * a * w q x y := by
  rw [w,←div_eq_mul_inv,le_div_iff₀ (pow_pos (pos _ _) _),mul_assoc]
  have e : (n:ℝ) ≤ width x y := Nat.cast_le.mpr g
  apply le_trans _ (coarse h z l)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e p) (pow_pos (pos _ _) _).le)
    (norm_nonneg _)

lemma small_outside (h : Tiny D x (p+q) a A) (l : Earlier x y Λ I) (v : Vacuum D)
    (g : Weight.sep x y+3 < n) :
    ∃ Z, Local D (hood_sub : each Λ (2*n) x ⊆ Λ) Z ∧
      ‖Z-A*pass v Λ I‖ * (n:ℝ)^p ≤ factor (p+q)*a*w q x y := by
  obtain ⟨Y,b,t⟩ := h.2 n (by omega)
  have s := pass_local v l.subset
  refine ⟨_,b.mul (s.up (within l (by omega)) _),?_⟩
  rw [←Matrix.sub_mul,w,←div_eq_mul_inv,le_div_iff₀ (pow_pos (pos _ _) _),mul_assoc]
  have e : width x y ≤ (n:ℝ) := Nat.cast_le.mpr g.le
  have q₀ := pow_le_pow_left₀ (pos x y).le e q
  have j := mul_le_mul (projected (Y-A) v I)
    (mul_le_mul_of_nonneg_left q₀ (by positivity : 0 ≤ (n:ℝ)^p))
    (mul_nonneg (by positivity) (pow_pos (pos x y) _).le) (norm_nonneg _)
  rw [←pow_add] at j
  exact (j.trans t).trans (le_mul_of_one_le_left (Moment.nonneg h)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))))

end Gibbs.Nearest
