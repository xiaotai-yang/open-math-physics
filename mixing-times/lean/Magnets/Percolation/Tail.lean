import Magnets.Percolation.Moment

/-! # Exponential tail for the largest component at every subcritical parameter -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def large (Λ : Region d) (z : ℝ) (x : Site d) (F : Finset (Edge d)) :=
  z < (reach Λ F {x}).card

lemma Trial.tail (g : Trial d p a b) (h : p ∈ Set.Icc (0:ℝ) 1)
    (u : 0 ≤ a) (v : 0 ≤ b) (k : K ⊆ axial Λ) (i : x ∈ Λ) (z : ℝ) :
    chance p K (large Λ z x) ≤ exp (b-a*z) := by
  classical
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm,chance,←expect_scale]
  refine le_trans (expect_le h ?_) (g.seed h u v k i)
  intro F _
  unfold population
  split
  · next m => rw [mul_one];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt m) u)
  rw [mul_zero]; exact exp_nonneg _

lemma Trial.union (g : Trial d p a b) (h : p ∈ Set.Icc (0:ℝ) 1)
    (u : 0 ≤ a) (v : 0 ≤ b) (k : K ⊆ axial Λ) (z : ℝ) :
    chance p K (fun F => ¬Sparse Λ F z) ≤ Λ.card * exp (b-a*z) := by
  have r : ∀ F ⊆ K, ¬Sparse Λ F z → ∃ x ∈ Λ, large Λ z x F := by
    intro F f e
    by_contra! y
    apply e
    intro x i
    exact ⟨_,reach_sub,seeds (singleton_subset_iff.mpr i) F (mem_singleton_self x),
      reach_sealed (fun a j => axial_internal Λ a (k (f j))) _,le_of_not_gt (y x i)⟩
  refine le_trans (finite_union (C:=large Λ z) h r) ?_
  rw [←nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x i => g.tail h u v k i z

lemma Trial.log_bound (g : Trial d p a b) (h : p ∈ Set.Icc (0:ℝ) 1)
    (u : 0 < a) (v : 0 ≤ b) (k : K ⊆ axial Λ)
    {N : ℝ} (i : (Λ.card:ℝ) ≤ N) (o : 1 ≤ log N) (A : ℝ) :
    chance p K (fun F => ¬Sparse Λ F ((A+1+b)/a * log N)) ≤ N^(-A) := by
  have w : 0 < N := zero_lt_one.trans_le (o.trans (log_le_self ((Nat.cast_nonneg _).trans i)))
  refine (g.union h u.le v k _).trans
    ((mul_le_mul_of_nonneg_right i (exp_nonneg _)).trans ?_)
  rw [Real.rpow_def_of_pos w]
  conv_lhs => lhs; rw [←exp_log w]
  rw [←exp_add]
  apply exp_le_exp.mpr
  rw [←mul_assoc,mul_div_cancel₀ _ u.ne']
  nlinarith [mul_le_mul_of_nonneg_left o v]

theorem Witness.logarithmic (g : Witness d p) (h : p ∈ Set.Icc (0:ℝ) 1)
    {A : ℝ} (r : 0 < A) :
    ∃ m : ℝ, 0 < m ∧ ∀ {Λ : Region d} {K : Finset (Edge d)} {N : ℝ},
      K ⊆ axial Λ → (Λ.card:ℝ) ≤ N → 1 ≤ log N →
        chance p K (fun F => ¬Sparse Λ F (m * log N)) ≤ N^(-A) := by
  obtain ⟨a,b,u,v,t⟩ := g.trial h
  exact ⟨(A+1+b)/a,by positivity,fun k i o => t.log_bound h u v.le k i o A⟩

theorem exponential (l : 0 ≤ p) (g : p < pc d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ {Λ : Region d} {K : Finset (Edge d)}, K ⊆ axial Λ → ∀ z : ℝ,
        chance p K (fun F => ¬Sparse Λ F z) ≤ Λ.card * exp (b-a*z) := by
  have h : p ∈ Set.Icc (0:ℝ) 1 := ⟨l,g.le.trans (pc_le_one _)⟩
  obtain ⟨a,b,u,v,t⟩ := (finite_criterion l g).trial h
  exact ⟨a,b,u,v,fun k => t.union h u.le v.le k⟩

end Percolation
end Magnets
