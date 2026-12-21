import JointAreaLaws.Schmidt

/-! Threshold truncation avoids both sorting and a rounding loss in the log rank. -/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Finset Real

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
theorem threshold_matrix (A : Matrix m n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix m n ℂ, (B.rank : ℝ) * δ ≤ trNorm A ∧
      matHsNorm (A - B) ^ 2 ≤ δ * trNorm A := by
  classical
  obtain ⟨V,hV,hcol⟩ := singular_columns A
  let d : n → ℂ := fun i => if δ ≤ singVals A i then 1 else 0
  let B := A * V * diagonal d * Vᴴ
  refine ⟨B,?_,?_⟩
  · have hr : B.rank ≤ (diagonal d).rank :=
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    rw [rank_diagonal] at hr
    have he : Fintype.card {i // d i ≠ 0} =
        (univ.filter fun i => δ ≤ singVals A i).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [d]
    rw [he] at hr
    calc
      _ ≤ ((univ.filter fun i => δ ≤ singVals A i).card : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hδ.le
      _ = ∑ _i ∈ univ.filter (fun i => δ ≤ singVals A i), δ := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ univ.filter (fun i => δ ≤ singVals A i), singVals A i :=
        sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ trNorm A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => singVals_nonneg A i)
  · rw [← matHsNorm_mul_unitary_right hV, matHsNorm_sq, matHsNormSq_eq_sum,
      Finset.sum_comm, Matrix.sub_mul]
    have e : B * V = A * V * diagonal d := by
      unfold B
      rw [Matrix.mul_assoc _ Vᴴ, unitaryGroup_conjTranspose_mul hV,
        Matrix.mul_one]
    rw [e, trNorm, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : δ ≤ singVals A i
    · simpa [Matrix.sub_apply, mul_diagonal, d, h] using mul_nonneg hδ.le (singVals_nonneg A i)
    · simp only [Matrix.sub_apply, mul_diagonal, d, if_neg h, mul_zero, sub_zero]
      rw [hcol, sq]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (singVals_nonneg A i)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def HasApproximation (X : Op (ι × κ)) (ε : ℝ) (D : ℕ) : Prop :=
  1 ≤ D ∧ ∃ Y : Op (ι × κ), osr Y ≤ D ∧ matHsNorm (X - Y) ≤ ε

theorem exists_approximation (X : Op (ι × κ)) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ D, HasApproximation X ε D := by
  refine ⟨max 1 (osr X),le_max_left _ _,X,le_max_right _ _,?_⟩
  simpa [matHsNorm, matHsNormSq_eq_sum] using hε

open Classical in
def approxRank (X : Op (ι × κ)) (ε : ℝ) :=
  if h : 0 ≤ ε then Nat.find (exists_approximation X h) else 1

theorem approxRank_spec (X : Op (ι × κ)) {ε : ℝ} (hε : 0 ≤ ε) :
    HasApproximation X ε (approxRank X ε) := by
  classical
  rw [approxRank, dif_pos hε]
  exact Nat.find_spec (exists_approximation X hε)

theorem approxRank_min {X : Op (ι × κ)} {ε : ℝ} {D : ℕ} (hε : 0 ≤ ε)
    (hD : HasApproximation X ε D) : approxRank X ε ≤ D := by
  classical
  rw [approxRank, dif_pos hε]
  exact Nat.find_min' (exists_approximation X hε) hD

variable [DecidableEq ι]

/-- Sharp conversion from an exact Schmidt-sum bound to an approximate rank.
The bound includes the zero matrix and arbitrarily small positive log budgets. -/
theorem log_approxRank_le (X : Op (ι × κ)) {B ε : ℝ} (hB : 0 ≤ B)
    (hs : schmidtSum X ≤ exp B) (hε : 0 < ε) (h1 : ε ≤ 1) :
    log (approxRank X ε) ≤ 2 * (B + log (1/ε)) := by
  let δ := ε^2 / exp B
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hr,he⟩ := threshold_matrix (flatten X) hd
  have eδ : δ * exp B = ε^2 := div_mul_cancel₀ _ (exp_pos _).ne'
  have e : matHsNorm (X - unflatten Y) ≤ ε := by
    rw [← flatten_hs, flatten_sub, flatten_unflatten]
    exact le_of_sq_le_sq (he.trans ((mul_le_mul_of_nonneg_left hs hd.le).trans_eq eδ)) hε.le
  have hD : approxRank X ε ≤ max 1 Y.rank := by
    apply approxRank_min hε.le
    refine ⟨le_max_left _ _,unflatten Y,?_,e⟩
    rw [osr, flatten_unflatten]
    exact le_max_right _ _
  have hpos : 0 < (approxRank X ε : ℝ) := by
    exact_mod_cast (approxRank_spec X hε.le).1
  apply (log_le_iff_le_exp hpos).mpr
  have hbudget : exp (2 * (B + log (1/ε))) * δ = exp B := by
    rw [two_mul, exp_add, exp_add, exp_log (by positivity : 0 < 1/ε)]
    unfold δ
    field_simp
  apply le_of_mul_le_mul_right _ hd
  rw [hbudget]
  refine (mul_le_mul_of_nonneg_right (show (approxRank X ε : ℝ) ≤ (max 1 Y.rank : ℕ)
    by exact_mod_cast hD) hd.le).trans ?_
  rw [Nat.cast_max, Nat.cast_one, max_mul_of_nonneg _ _ hd.le]
  apply max_le _ (hr.trans hs)
  rw [one_mul]
  have hb := Real.one_le_exp_iff.mpr hB
  exact (div_le_self (sq_nonneg ε) hb).trans ((by nlinarith : ε^2 ≤ 1).trans hb)

end JointAreaLaws
