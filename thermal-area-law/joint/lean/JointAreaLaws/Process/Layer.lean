import JointAreaLaws.Process.Steps

/-! A parallel layer of independent local factors has first-order error controlled by the sum of their budgets. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {P U : Op X} {x y : ℝ}

omit [Nonempty X] in
theorem Expansion.enlarge (h : Expansion P U x) (hxy : x ≤ y) : Expansion P U y := by
  have hx := h.nonneg
  exact ⟨h.size.trans hxy,h.value.trans (exp_le_exp.mpr hxy),h.shift.trans
    (mul_le_mul hxy (exp_le_exp.mpr hxy) (exp_pos _).le (hx.trans hxy)),
    h.rem.trans (mul_le_mul (pow_le_pow_left₀ hx hxy _) (exp_le_exp.mpr hxy)
      (exp_pos _).le (sq_nonneg _))⟩

omit [Nonempty X] [Nonempty Y] in
theorem Expansion.embed (h : Expansion P U x) (f : Op X →⋆ₐ[ℂ] Op Y) :
    Expansion (f P) (f U) x := by
  refine ⟨(embed_norm _ _).trans h.size,(embed_norm _ _).trans h.value,?_,?_⟩
  · simpa using (embed_norm f (P-1)).trans h.shift
  · simpa using (embed_norm f (P-1-U)).trans h.rem

def mask (s : Finset I) (A : I → Op X) := tensor (fun i => if i ∈ s then A i else 1)

omit [Nonempty X] in
theorem mask_insert (s : Finset I) (i : I) (hi : i ∉ s) (A : I → Op X) :
    mask (insert i s) A = oneFactor i (A i) * mask s A := by
  rw [mask,oneFactor,mask,tensor_mul]
  congr 1;funext j
  by_cases hj : j = i
  · subst j;simp [hi]
  simp [hj]

omit [Nonempty X] in
theorem mask_combine (s : Finset I) (A B : I → Op X) :
    mask sᶜ B * mask s A = tensor (s.piecewise A B) := by
  rw [mask,mask,tensor_mul]
  congr 1;funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem mask_norm (s : Finset I) {A : I → Op X} (h : ∀ i ∈ s, ‖A i‖ ≤ 1) :
    ‖mask s A‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [mask,tensor_one]
  | insert i s hi ih =>
    rw [mask_insert s i hi,Replica.single_map]
    exact (norm_mul_le _ _).trans (mul_le_one₀ ((embed_norm _ _).trans (h i (by simp)))
      (norm_nonneg _) (ih fun j hj => h _ (by simp [hj])))

theorem mask_expansion (s : Finset I) {A B : I → Op X} {c : I → ℝ}
    (h : ∀ i ∈ s, Expansion (A i) (B i) (c i)) :
    Expansion (mask s A) (∑ i ∈ s,oneFactor i (B i)) (∑ i ∈ s,c i) := by
  induction s using Finset.induction_on with
  | empty => simpa [mask,tensor_one] using (Expansion.identity (A := Op (I → X)))
  | insert i s hi ih =>
    rw [mask_insert s i hi,sum_insert hi,sum_insert hi,Replica.single_map,Replica.single_map]
    exact ((h i (by simp)).embed _).mul (ih fun j hj => h _ (by simp [hj]))

variable {z : ℂ} {A B : Op (I → X)} {G : I → Energy X}

def totals (B : Op (I → X)) (G : I → Energy X) (s : Finset I) :=
  B + ∑ i ∈ sᶜ,oneFactor i (G i).mat

theorem layer_expansion (s : Finset I) {c : I → ℝ}
    (h : Expansion A ((-z) • B) y)
    (hg : ∀ i, ‖(-z) • (G i).mat‖ ≤ c i)
    (hc : y + ∑ i,c i ≤ x) :
    Expansion (A * mask sᶜ (fun i => heat (G i) z)) ((-z) • totals B G s) x := by
  have he := h.mul (mask_expansion sᶜ (A := fun i => heat (G i) z) (B := fun i => (-z) • (G i).mat)
    (c := c) (fun i _ => Expansion.exact_exp (hg i)))
  have hu : y + ∑ i ∈ sᶜ,c i ≤ x := (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (norm_nonneg _).trans (hg i)))).trans hc
  simpa only [totals,smul_add,Finset.smul_sum,Replica.single_map,map_smul] using he.enlarge hu


end JointAreaLaws.Process
