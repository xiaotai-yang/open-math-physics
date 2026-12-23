import GibbsDepth.Propagator
import GibbsDepth.GateCalculus

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth

/-! ### The weights of the monomials on a simplex -/

/-- **The integral of a monomial over a simplex.** The integral of `s₁^{m₁} ⋯ s_k^{m_k}` over `0 < s₁ < ⋯ < s_k < 1` is the
product of the numbers `1 / (j + m₁ + ⋯ + m_j)` for `j = 1, …, k`. -/
def simplexWeight (m : List ℕ) : ℝ :=
  ((List.range m.length).map fun j => ((j + 1 + (m.take (j + 1)).sum : ℕ) : ℝ)⁻¹).prod

@[simp] theorem simplexWeight_nil : simplexWeight [] = 1 := by simp [simplexWeight]

/-- The last time variable is integrated last. -/
theorem simplexWeight_concat (m : List ℕ) (a : ℕ) :
    simplexWeight (m ++ [a]) = simplexWeight m * ((m.length + 1 + (m.sum + a) : ℕ) : ℝ)⁻¹ := by
  rw [simplexWeight, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, List.take_of_length_le (by simp), List.sum_append,
    List.sum_singleton, simplexWeight]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.mem_range.mp hj))]

theorem simplexWeight_pos (m : List ℕ) : 0 < simplexWeight m :=
  List.prod_pos fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact inv_pos.mpr (by exact_mod_cast (by omega : 0 < j + 1 + (m.take (j + 1)).sum))

theorem simplexWeight_nonneg (m : List ℕ) : 0 ≤ simplexWeight m := (simplexWeight_pos m).le

/-- The weight is at most the volume of the simplex. -/
theorem simplexWeight_le (m : List ℕ) : simplexWeight m ≤ 1 / (m.length).factorial := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m a ih =>
    rw [simplexWeight_concat, List.length_append, List.length_singleton, Nat.factorial_succ, Nat.cast_mul,
      one_div, mul_inv, mul_comm, ← one_div (m.length.factorial : ℝ)]
    refine mul_le_mul (inv_anti₀ (by positivity) ?_) ih (simplexWeight_nonneg m) (by positivity)
    exact_mod_cast (by omega : m.length + 1 ≤ m.length + 1 + (m.sum + a))

theorem simplexWeight_le_one (m : List ℕ) : simplexWeight m ≤ 1 :=
  (simplexWeight_le m).trans (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (Nat.cast_nonneg _))

end GibbsDepth
