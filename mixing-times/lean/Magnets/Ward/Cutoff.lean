import Magnets.Ward.Overlap

/-! # Real part of the spatial construction -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


def cutoff (o : Site 2) (n t : ℕ) (z x : Site 2) :=
  cap o n z * cap o n x * gram t z x

lemma cutoff_unit (p : 0 < n) (q : 0 < t) (o z x : Site 2) :
    cutoff o n t z x ∈ Set.Icc (0:ℝ) 1 := by
  have a := cap_unit p o z
  have b := cap_unit p o x
  have c := gram_unit q z x
  exact ⟨mul_nonneg (mul_nonneg a.1 b.1) c.1,
    mul_le_one₀ (mul_le_one₀ a.2 b.1 b.2) c.1 c.2⟩

lemma cap_loss (p : 0 < n) (v : ridge o n x ≠ ridge o n y)
    (h : Near s a x) (k : Near s a y) :
    1 - cap o n a ≤ s*invs n := by
  have i := rad_diff o h
  have j := rad_diff o h.symm
  have u := rad_diff o k
  have w := rad_diff o k.symm
  unfold ridge at v
  have e : n ≤ s + min n (min (rad o a - 2*n) (5*n - rad o a)) := by omega
  have t := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at t
  unfold cap
  linarith only [invs_cancel p,mul_le_mul_of_nonneg_right t (invs_pos p).le]

lemma cutoff_loss (p : 0 < n) (q : 0 < t) (j : t ≤ n) (v : ridge o n x ≠ ridge o n y)
    (h : Near s z x) (k : Near s z y) : |cutoff o n t z x - 1| ≤ 39*(s*invs t) := by
  have a := cap_loss p v h k
  have b := cap_loss p v (near_self x (s+s)) (h.symm.trans k)
  have c := gram_near q h
  have l := inv_anti₀ (Nat.cast_pos.mpr q : (0:ℝ)<t) (Nat.cast_le.mpr j)
  change invs n ≤ invs t at l
  rw [Nat.cast_add] at b
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (cutoff_unit p q _ _ _).2),cutoff]
  have α := cap_unit p o z
  have β := cap_unit p o x
  have γ := gram_unit q z x
  have d := mul_nonneg (sub_nonneg.mpr α.2) (sub_nonneg.mpr β.2)
  have e := mul_nonneg (sub_nonneg.mpr (mul_le_one₀ α.2 β.1 β.2)) (sub_nonneg.mpr γ.2)
  linarith only [a,b,d,e,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) s),
    (neg_le_abs _).trans c]

lemma cutoff_diff (p : 0 < n) (q : 0 < t) (o : Site 2)
    (h : Near s z x) (k : Near s z y) (m : Near r x y) :
    |cutoff o n t z y - cutoff o n t z x| ≤ invs n*r + 108*(s*invs t)*(invs t*r) := by
  have a := cap_unit p o z
  have b := cap_unit p o x
  have c := gram_unit q z y
  have e : cutoff o n t z y - cutoff o n t z x =
      cap o n z*gram t z y * (cap o n y-cap o n x) +
      cap o n z*cap o n x * (gram t z y-gram t z x) := by unfold cutoff;ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg a.1 c.1),abs_mul,abs_of_nonneg (mul_nonneg a.1 b.1)]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ a.2 c.1 c.2)).trans
    (cap_lip p o m)) ((mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ a.2 b.1 b.2)).trans
      (gram_flat q h k m))

end Magnets.Ward
