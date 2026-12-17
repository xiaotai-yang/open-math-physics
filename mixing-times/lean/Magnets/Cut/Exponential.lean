import Magnets.Cut.Scale

/-!
# Exponential decay of two-spin correlations at every imaginary time

The radius and constants are independent of the volume, sites, signs
and bond strengths within the stated range.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

lemma dyadic (R : ℕ) (p : 0 ≤ J) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, distanceBound R J (k*L) ((1/2)^k) := by
  obtain ⟨N,i,δ,g,h,b,v⟩ := choose R p
  refine ⟨N+R+R,by omega,fun k => ?_⟩
  induction k with
  | zero => rw [zero_mul,pow_zero];exact initial _ _
  | succ k ih => rw [Nat.succ_mul,pow_succ];exact step_bound g h (by positivity) b ih v

lemma decay_rate {L : ℕ} (p : 0 < L) {n k : ℕ} (h : n ≤ (k+1)*L) :
    (1/2:ℝ)^k ≤ 2*exp (-(log 2/L)*n) := by
  have l : (0:ℝ)<L := by exact_mod_cast p
  have u : (n:ℝ) ≤ (k+1:ℝ)*L := by exact_mod_cast h
  have j : log 2 * (n:ℝ) / L ≤ log 2 * (k+1:ℝ) := by
    rw [div_le_iff₀ l,mul_assoc]
    exact mul_le_mul_of_nonneg_left u (log_pos (by norm_num)).le
  rw [one_div,inv_pow,← exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul,
    ← exp_neg,log_exp,← exp_add,exp_le_exp]
  rw [neg_mul,div_mul_eq_mul_div]
  linarith only [j]

theorem exponential (R : ℕ) (p : 0 ≤ J) :
    ∃ α : ℝ, 0 < α ∧
    ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
      {s : Site 2 → ℝ}, Aligned D R J E j s → ∀ (x y : Λ),
      Window D s x y (2*exp (-α*rad x.val y.val)) := by
  obtain ⟨L,l,h⟩ := dyadic R p
  refine ⟨log 2/L,div_pos (log_pos (by norm_num)) (by positivity),?_⟩
  intro Λ D E j s a x y t u
  let n := rad x.val y.val
  by_cases k : n = 0
  · change _ ≤ 2*exp (_*(n:ℝ))
    rw [k,Nat.cast_zero,mul_zero,exp_zero]
    exact (a.corr_unit x y u).trans (by norm_num)
  let m := (n-1)/L
  have v : m*L ≤ n-1 := Nat.div_mul_le_self _ _
  have w : n ≤ (m+1)*L := by
    have b := Nat.lt_mul_div_succ (n-1) l
    rw [Nat.mul_comm]
    change n-1 < L*(m+1) at b
    omega
  have q : ¬ Near (m*L) x.val y.val := by rw [← nearby];change ¬ n ≤ _;omega
  exact (h m a x y q t u).trans (decay_rate l w)

end Magnets.Lee
