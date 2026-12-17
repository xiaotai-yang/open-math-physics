import Magnets.Contour.Expand

/-! # Cost of a contour in the exponential moment -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

variable {S₀ Γ Δ : Finset (Finset (Edge d))}

variable {p α B₀ : ℝ}
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {s : Ω → Site d → Bool}

def base (d : ℕ) : ℝ := 2^d * exp (2*d)
def growth (d : ℕ) : ℝ := 2^stencil d * base d
def tolerance (d : ℕ) : ℝ := (32*((d:ℝ)+1)*(growth d+1))⁻¹

lemma growth_pos (d : ℕ) : 0 < growth d := by unfold growth base; positivity

lemma tolerance_pos (d : ℕ) : 0 < tolerance d := by
  have := growth_pos d
  unfold tolerance;positivity

lemma tolerance_cost (d : ℕ) :
    tolerance d ≤ 1 ∧ growth d * tolerance d ≤ 1/2 ∧
    d * (2*(growth d * tolerance d)) ≤ 1/8 := by
  have p := growth_pos d
  have q : 0 ≤ (d:ℝ) := by positivity
  unfold tolerance
  constructor
  · apply inv_le_one_of_one_le₀; nlinarith
  rw [←div_eq_mul_inv,←mul_div_assoc,←mul_div_assoc]
  constructor <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith

lemma exp_increment (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_nonneg x)
  rw [←exp_add,neg_add_cancel,exp_zero] at h
  linarith

lemma extra_bound (d n k : ℕ) : extra d n k ≤ base d ^ k / (n+1:ℝ) := by
  have o : 0 < (n:ℝ)+1 := by positivity
  have h : (price d n k : ℝ)/(n+1:ℝ) ≤ k*(2*(d:ℝ)) := by
    rw [div_le_iff₀ o]
    have t : price d n k ≤ 2*d*(n+1)*k := min_le_left _ _
    apply (Nat.cast_le.mpr t).trans
    push_cast
    exact le_of_eq (by ring)
  have a : (price d n k:ℝ) ≤ ((2:ℝ)^d)^k := by
    rw [←pow_mul,mul_comm d k,pow_mul]
    have e := (show price d n k ≤ k^d from min_le_right _ _).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
    exact_mod_cast e
  have t := exp_le_exp.mpr h
  rw [exp_nat_mul] at t
  refine (exp_increment _).trans ?_
  rw [div_mul_eq_mul_div,base,mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul a t (exp_nonneg _) (by positivity)) o.le

lemma series (h : 0 ≤ p) (v : p ≤ 1/2) (m : ℕ) :
    ∑ i ∈ Ico 1 (m+1), p^i ≤ 2*p := by
  rw [sum_Ico_eq_sum_range]
  have l (n : ℕ) : ∑ i ∈ range n, p^(1+i) ≤ 2*p := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [sum_range_succ']
      simp only [←Nat.add_assoc,pow_succ,←sum_mul,Nat.add_zero]
      nlinarith
  exact l _

end Contour
end Magnets
