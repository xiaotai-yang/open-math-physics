import GibbsDepth.SerialUpdate

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace SerialPath

/-- The depth of the executor is at most `5 X⁵` if all its parameters are at most `X`. -/
theorem serialDepth_le {q L c dK d w r σ k X : ℕ} (hX : 1 ≤ X) (h1 : dK ≤ X) (h2 : 8 * L + 2 ≤ X)
    (h3 : 2 ^ k ≤ X) (h4 : d ≤ X) (h5 : σ + w + 1 ≤ X) (h6 : synthDepth q (r + 2) ≤ X)
    (h7 : 2 * (2 * c + 3 * L) ≤ X) (h8 : 2 * (w + k) ^ 2 + 2 ≤ X) :
    SerialExec.serialDepth q L c dK d w r σ k ≤ 5 * X ^ 5 := by
  unfold SerialExec.serialDepth
  have h3' : 2 ^ k - 1 ≤ X := (Nat.sub_le _ _).trans h3
  calc 2 * (dK * (8 * L + 2)) + (2 ^ k * (d * ((σ + w + 1) * synthDepth q (r + 2)) * (8 * L + 2) +
        2 * (2 * c + 3 * L)) + (2 ^ k - 1) * ((2 * (w + k) ^ 2 + 2) * (8 * L + 2)))
      ≤ 2 * (X * X) + (X * (X * (X * X) * X + X) + X * (X * X)) := by gcongr
    _ ≤ 5 * X ^ 5 := by
      have hX2 : X ^ 2 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
      have hX3 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
      have hX4 : X ^ 2 ≤ X ^ 5 := hX2
      nlinarith

end SerialPath

namespace SerialPath

theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    omega

theorem pow_clog_le (q m : ℕ) (hq : 2 ≤ q) : q ^ Nat.clog q (m + 1) ≤ q * (m + 1) := by
  rcases Nat.lt_or_ge (m + 1) 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega)]; nlinarith
  · have h1 := Nat.pow_pred_clog_lt_self (b := q) (by omega) (show 1 < m + 1 by omega)
    have h2 : 0 < Nat.clog q (m + 1) := Nat.clog_pos (by omega) h
    have h3 : q ^ Nat.clog q (m + 1) = q * q ^ (Nat.clog q (m + 1)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
    rw [h3]
    exact Nat.mul_le_mul_left q h1.le

theorem clog_le_succ (q m : ℕ) (hq : 2 ≤ q) : Nat.clog q (m + 1) ≤ m + 1 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact (Nat.lt_pow_self (by omega)).le

/-- The number of flags of the tree is linear in the size of the key. -/
theorem clog_length_le (q m b nd n : ℕ) (hq : 2 ≤ q) (hn : n ≤ (2 * m + 1) * q ^ (nd + 2 * b)) :
    Nat.clog 2 n ≤ 2 * m + 1 + q * (nd + 2 * b) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  refine hn.trans ?_
  calc (2 * m + 1) * q ^ (nd + 2 * b) ≤ 2 ^ (2 * m + 1) * (2 ^ q) ^ (nd + 2 * b) :=
        Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (2 * m + 1 + q * (nd + 2 * b)) := by rw [← pow_mul, ← pow_add]

end SerialPath

end GibbsDepth
