import Magnets.Ward.Concrete

/-! # A band for every integer radius -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


lemma local_weight (o x : Site 2) (p : 0 < n) (q : 0 < t) (v : 1000 ≤ K) :
    ∑ a ∈ centers o n, (if a ∈ ball x (4*t) then coeff n t else 0) ≤ K*t*invs n := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have c := card_le_card (show (centers o n).filter (fun a => a ∈ ball x (4*t)) ⊆
    ball x (4*t) from fun _ h => (mem_filter.mp h).2)
  refine (mul_le_mul (Nat.cast_le.mpr c) (coeff_bound p q) (weight_nonneg p q)
    (Nat.cast_nonneg _)).trans ?_
  rw [ball_card]
  push_cast
  have i := invs_pos p
  have j := invs_pos q
  have b : (1:ℝ) ≤ t := Nat.one_le_cast.mpr q
  have m : (2*(4*(t:ℝ))+1)^2*4 ≤ 1000*(t:ℝ)^2 := by nlinarith
  linear_combination (invs n*invs t)*m + (1000*t*invs n)*invs_cancel q + (t*invs n)*v

def concrete (o : Site 2) (q : 0 < t) (j : t ≤ n) (v : 1000 ≤ K) :
    Band (macroSpin o n) n t K :=
  { index := Site 2
    all := centers o n
    center := id
    field := wave o n t
    weight := coeff n t
    positive := q
    fits := j
    nonneg := weight_nonneg (q.trans_le j) q
    packet := fun a _ => ⟨q,by linarith,wave_small _ _ _ _,
      fun x => (wave_size (q.trans_le j) q o a x).trans (by linarith),
      wave_gradient (q.trans_le j) q j (by linarith) o a⟩
    mass := total_weight o (q.trans_le j) q v
    overlap := fun x => local_weight _ _ (q.trans_le j) q v
    approx := wave_smooth (q.trans_le j) q j (by linarith) o }

lemma macro_full (p : 0 < n) (u : Near (3*n) o x) : macroSpin o n x = 1 := by
  have i := nearby.mpr u
  have m : ridge o n x = n := by unfold ridge; omega
  rw [macroSpin,m,mul_comm,invs_cancel p,Complex.ofReal_one]

lemma macro_off (u : ¬ Near (4*n) o x) : macroSpin o n x = 0 := by
  rw [←nearby] at u
  simp [macroSpin,ridge,Nat.sub_eq_zero_of_le (le_of_not_ge u)]

lemma macro_size (p : 0 < n) (o x : Site 2) : ‖macroSpin o n x‖ ≤ 1 := by
  have y := ramp_unit p (show ridge o n x ≤ n from min_le_left _ _)
  rw [macroSpin,Complex.norm_real,norm_of_nonneg y.1]
  exact y.2

end Magnets.Ward
