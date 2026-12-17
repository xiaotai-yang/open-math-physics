import Magnets.Ward.Angle

/-! # A concrete family of finite-radius profiles -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


def wave (o : Site 2) (n t : ℕ) (a : Site 2) : Profile :=
  fun x => (cap o n x:ℂ) * tent t a x * cis (angle o n t x)

def centers (o : Site 2) (n : ℕ) := ball o (6*n)
def coeff (n t : ℕ) := (t*invs n)/mass t

lemma weight_nonneg (p : 0 < n) (q : 0 < t) : 0 ≤ coeff n t :=
  div_nonneg (mul_nonneg (by positivity) (invs_pos p).le) (mass_pos q).le

lemma wave_size (p : 0 < n) (q : 0 < t) (o a x : Site 2) :
    ‖wave o n t a x‖ ≤ 1 := by
  have d := cap_unit p o x
  have e := tent_unit q a x
  rw [wave,norm_mul,norm_cis,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
    norm_of_nonneg d.1,norm_of_nonneg e.1]
  exact mul_le_one₀ d.2 e.1 e.2

lemma wave_off (h : ¬Near (5*n) o x ∨ Near (2*n) o x) (t : ℕ) (a : Site 2) :
    wave o n t a x = 0 := by
  simp only [← nearby] at h
  have z : min n (min (rad o x - 2*n) (5*n - rad o x)) = 0 := by omega
  simp only [wave,cap,z,Nat.cast_zero,zero_mul,Complex.ofReal_zero]

lemma wave_small (o a : Site 2) (n t : ℕ) : Within (ball a t) (wave o n t a) := by
  intro x k
  have y : a ∉ ball x t := fun h => k (mem_ball.mpr (mem_ball.mp h).symm)
  rw [wave,tent_zero y,Complex.ofReal_zero,mul_zero,zero_mul]

lemma wave_column (o : Site 2) (p : t ≤ n) (z x : Site 2) :
    column (centers o n) (coeff n t) (wave o n t) z x =
      ((t*invs n:ℝ):ℂ)*carrier o n t z x := by
  by_cases b : Near (5*n) o z
  · have i : ball z t ⊆ centers o n := fun _ h =>
      mem_ball.mpr ((b.trans (mem_ball.mp h)).mono (by omega))
    rw [carrier,cutoff,gram_eq _ _ _ i,column,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,wave,coeff,map_mul,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_sum,div_eq_mul_inv]
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  have h : ∀ a, wave o n t a z = 0 := wave_off (Or.inl b) t
  have j : 5*n - rad o z = 0 := by rw [←nearby] at b;omega
  simp [column,h,carrier,cutoff,cap,j]

lemma wave_gradient (p : 0 < n) (q : 0 < t) (j : t ≤ n) (k : 4 ≤ K)
    (o a : Site 2) : Lipschitz (K*invs t) (wave o n t a) := by
  intro x y r h
  have e : wave o n t a y-wave o n t a x =
      ((cap o n y:ℂ)-cap o n x)*tent t a y*cis (angle o n t y) +
      (cap o n x:ℂ)*((tent t a y:ℂ)-tent t a x)*cis (angle o n t y) +
      (cap o n x:ℂ)*tent t a x*(cis (angle o n t y)-cis (angle o n t x)) := by
    unfold wave;ring
  rw [e]
  have i := invs_pos q
  have v : invs n ≤ invs t := inv_anti₀ (by positivity) (Nat.cast_le.mpr j)
  have α := cap_unit p o x
  have β := tent_unit q a y
  have γ := tent_unit q a x
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_cis,mul_one,←Complex.ofReal_sub,Complex.norm_real,
    norm_of_nonneg α.1,norm_of_nonneg β.1,norm_of_nonneg γ.1,norm_eq_abs]
  have a₁ := ((mul_le_of_le_one_right (abs_nonneg _) β.2).trans (cap_lip p o h)).trans
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg r))
  have a₂ := (mul_le_of_le_one_left (abs_nonneg _) α.2).trans (tent_lip q a h)
  have a₃ := (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ α.2 γ.1 γ.2)).trans
    ((cis_diff _ _).trans (mul_le_mul_of_nonneg_left (angle_lip q o n h) zero_le_two))
  linarith only [a₁,a₂,a₃,mul_le_mul_of_nonneg_right k (show 0 ≤ invs t*r by positivity)]

end Magnets.Ward
