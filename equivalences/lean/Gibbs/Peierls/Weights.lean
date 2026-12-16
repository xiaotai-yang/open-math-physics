import Gibbs.Peierls.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The sum of the costs of all minimal separating cuts -/
noncomputable section
namespace Gibbs.Peierls
open Finset Real
variable {n k : ℕ} {i : Index n} {A : Finset (Finset (Bond n))}

lemma Critical.pos {C : Finset (Bond n)} (p : Critical i C) : 0 < C.card := by
  obtain ⟨σ,h,rfl⟩ := p.1
  exact h.positive

theorem all_roots (p : ∀ C ∈ A, Critical i C) (s : ∀ C ∈ A, C.card = k) :
    A.card ≤ 3*k*2^(18*k) := by
  let f (e : Bond n) := A.filter (fun C => e ∈ C)
  have cover : A ⊆ (roots i k).biUnion f := by
    intro C hC
    obtain ⟨σ,v,rfl⟩ := (p C hC).1
    obtain ⟨e,b,r⟩ := v.root (s _ hC)
    exact mem_biUnion.mpr ⟨e,b,mem_filter.mpr ⟨hC,r⟩⟩
  have c (e : Bond n) : (f e).card ≤ 2^(18*k) :=
    rooted_count (i := i) e (f e) (fun C hC => p C (mem_filter.mp hC).1)
      (fun C hC => s C (mem_filter.mp hC).1) (fun _ hC => (mem_filter.mp hC).2)
  refine (card_le_card cover).trans (card_biUnion_le.trans
    ((sum_le_sum fun e _ => c e).trans ?_))
  rw [sum_const_nat (m := 2^(18*k)) (fun _ _ => rfl)]
  exact Nat.mul_le_mul_right _ (roots_size i k)

def cost : ℝ := log (2^30)
def q : ℝ := (2^30)⁻¹

lemma q_pos : 0 < q := by unfold q;positivity

lemma cost_pos : 0 < cost := log_pos (by norm_num : (1:ℝ) < 2^30)

lemma q_eq : q = exp (-cost) := by rw [cost,exp_neg,exp_log (by positivity)];rfl

lemma price_le (p : ∀ C ∈ A, Critical i C) (s : ∀ C ∈ A, C.card = k) :
    ∑ C ∈ A, q^C.card ≤ 3*(1/2048:ℝ)^k := by
  have k2 : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h : (A.card:ℝ) ≤ 3*k*2^(18*k) := by exact_mod_cast all_roots p s
  have hq := q_pos
  calc
    _ = (A.card:ℝ)*q^k := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun C u => by rw [s C u]
    _ ≤ 3*(k:ℝ)*2^(18*k)*q^k := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 3*2^k*2^(18*k)*q^k := by gcongr
    _ = 3*(1/2048:ℝ)^k := by
      rw [pow_mul, mul_assoc 3, mul_assoc 3,← mul_pow,← mul_pow]
      unfold q
      norm_num

lemma cut_series (N : ℕ) :
    ∑ j ∈ range N, 3*(1/2048:ℝ)^(j+1) ≤ 1/64 := by
  have h := geom_sum_mul_neg (1/2048:ℝ) N
  simp_rw [pow_succ]
  rw [← mul_sum,← sum_mul]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2048) N]

theorem total_price (p : ∀ C ∈ A, Critical i C) :
    ∑ C ∈ A, q^C.card ≤ 1/64 := by
  let N := Fintype.card (Bond n)
  have h (C) (t : C ∈ A) : C.card-1 ∈ range N := by
    have u := (p C t).pos
    have a : C.card ≤ N := card_le_univ C
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to h]
  refine (sum_le_sum ?_).trans (cut_series N)
  intro j _
  apply price_le (i := i) (fun C t => p C (mem_filter.mp t).1)
  intro C t
  have a := (p C (mem_filter.mp t).1).pos
  have b : C.card-1 = j := (mem_filter.mp t).2
  omega

end Gibbs.Peierls
