import Magnets.Ward.Atom

/-! # One-term error for a full band -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma atom_budget {b d : ℝ} (i : 1 ≤ K) (p : 0 < n) (q : 0 < t) (j : 1 ≤ b)
    (v : 0 ≤ d) (m : (s:ℝ) ≤ b) :
    (K*t*invs n*(b^4*d*(K*invs t)^2) + 3*b^2*d*tolerance K n t s) *
        (invs n*b) ≤ b^8*d * (4*K^3*(invs n)^2*loss n t 1) := by
  have x := invs_pos p
  have y := invs_pos q
  have a := zero_lt_one.trans_le j
  have n₀ := zero_lt_one.trans_le i
  have l : invs t ≤ loss n t 1 := by
    simp only [loss,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have g := loss_pos p q 1
  have e : tolerance K n t s ≤ K * invs n * (b * loss n t 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [loss,Nat.cast_one,one_mul]
    linarith only [mul_le_mul_of_nonneg_right m y.le,
      mul_le_mul_of_nonneg_right j (show 0 ≤ t*invs n by positivity)]
  rw [add_mul]
  have a₁ : K*t*invs n*(b^4*d*(K*invs t)^2)*(invs n*b) =
      b^5*d * (K^3*(invs n)^2*invs t) := by
    linear_combination (b^5*d*K^3*(invs n)^2*invs t) * invs_cancel q
  rw [a₁]
  calc
    _ ≤ b^8*d*(K^3*(invs n)^2*loss n t 1) +
        3*b^2*d*(K*invs n*(b*loss n t 1))*(invs n*b) := by
      have h := pow_le_pow_right₀ j (by decide : 5 ≤ 8)
      gcongr
    _ = b^8*d*(K^3*(invs n)^2*loss n t 1) + b^4*d*(3*K*(invs n)^2*loss n t 1) := by ring
    _ ≤ b^8*d*(K^3*(invs n)^2*loss n t 1) + b^8*d*(3*K^3*(invs n)^2*loss n t 1) := by
      have h := pow_le_pow_right₀ j (by decide : 4 ≤ 8)
      have h' := le_self_pow₀ i (by decide : (3:ℕ) ≠ 0)
      gcongr
    _ = _ := by ring

variable (W : Band h n t K)

def Band.drift (e : Term Λ) (a b c : Axis) (z : ℂ) :=
  (∑ i ∈ W.all, (W.weight:ℂ) • rotateTwice a b (W.field i) (e.part c h)) -
    z • (Complex.I • value (fun a => e.part a h) a b c h)

lemma Band.drift_bound (i : 1 ≤ K) (q : Lipschitz (invs n) h) (g : star h = h)
    (v : Frame a b c z) (e : Term Λ) (m : Small e.sites t) :
    ‖W.drift e a b c z‖ ≤ e.fee*(4*K^3*(invs n)^2*loss n t 1) := by
  have k := invs_pos W.positive
  have d := invs_pos W.large
  have j := cost_nonneg e.sites
  have u := e.nonneg
  have x := W.local_sum (show 0 ≤ cost e.sites^4*e.size*(K*invs t)^2 by positivity)
    (fun l => rotateTwice a b (offset (W.field l) e.left) (e.val c)) e.left
    (fun l h k => e.away m (W.packet l h).small k a b c)
    (fun l h => e.quadratic (W.packet l h).slope (W.packet l h).pos.le a b c)
  have y := e.control a b c (W.approx e.left e.sites.card) (W.tol i _).le
  have w : W.drift e a b c z = e.df h •
      ((∑ l ∈ W.all, (W.weight:ℂ) • rotateTwice a b (W.field l) (e.val c)) -
        z • (Complex.I • value e.val a b c h)) := by
    simp only [drift,Term.part,rotateTwice,turn_smulR,value,←smul_sub]
    conv_rhs => rw [smul_sub,Finset.smul_sum]
    congr 1
    · exact sum_congr rfl fun l _ => smul_comm _ _ _
    · rw [smul_comm Complex.I (e.df h),smul_comm z (e.df h)]
  rw [w,W.transfer e.vector v e.left g,norm_smul,mul_comm]
  have b := norm_add_le (∑ l ∈ W.all, (W.weight:ℂ) • rotateTwice a b (offset (W.field l) e.left) (e.val c)) (z • transport e.val a b c (W.col e.left + Complex.I • h))
  rw [norm_smul,v.norm,one_mul] at b
  exact (mul_le_mul (b.trans (add_le_add x y)) (e.slope q d.le) (norm_nonneg _)
    ((norm_nonneg _).trans (b.trans (add_le_add x y)))).trans (atom_budget i W.large W.positive (cost_one _)
      e.nonneg (le_add_of_nonneg_left zero_le_one))

end Magnets.Ward
