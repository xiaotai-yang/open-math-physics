import JointAreaLaws.AnalyticTest

/-!
Physical Schatten norms parametrized by reciprocal exponent. This includes
the endpoints, permutation invariance and multiplicativity on products.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix Finset CkgGap Real
open scoped Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sx (x : ℝ) (A : Op ι) := if x = 0 then opNorm A else schattenNorm (1/x) A

theorem unitBall_iff (x : ℝ) (A : Op ι) : unitBall x A ↔ sx x A ≤ 1 := by
  simp only [unitBall,sx]; split <;> rfl

@[simp] theorem sx_zero (A : Op ι) : sx 0 A = opNorm A := if_pos rfl
@[simp] theorem sx_one (A : Op ι) : sx 1 A = trNorm A := by simp [sx,schattenNorm_one]
theorem sx_pos {x : ℝ} (hx : 0 < x) (A : Op ι) :
    sx x A = schattenNorm (1/x) A := if_neg hx.ne'

theorem sx_nonneg (x : ℝ) (A : Op ι) : 0 ≤ sx x A := by
  unfold sx
  split
  · exact opNorm_nonneg _
  · exact schattenNorm_nonneg _ _

theorem sx_smul {x : ℝ} (hx : 0 ≤ x) (c : ℂ) (A : Op ι) :
    sx x (c • A) = ‖c‖ * sx x A := by
  rcases hx.eq_or_lt with he|ht
  · rw [← he,sx_zero,sx_zero,opNorm_smul]
  rw [sx_pos ht,sx_pos ht,schattenNorm_smul (by positivity : 0 < 1/x)]

theorem sx_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) (A B : Op ι) :
    sx (x+y) (A*B) ≤ sx x A * sx y B := by
  rcases hx.eq_or_lt with e|hx
  · rw [← e,zero_add,sx_zero]
    rcases hy.eq_or_lt with e'|hy
    · rw [← e',sx_zero,sx_zero]; exact opNorm_mul_le _ _
    rw [sx_pos hy,sx_pos hy]
    exact schattenNorm_opNorm_mul_le ((one_le_div hy).mpr (by linarith)) _ _
  rcases hy.eq_or_lt with e|hy
  · rw [← e,add_zero,sx_zero,sx_pos hx,sx_pos hx]
    exact schattenNorm_mul_opNorm_le ((one_le_div hx).mpr (by linarith)) _ _
  have ht := add_pos hx hy
  rw [sx_pos ht,sx_pos hx,sx_pos hy]
  exact schattenNorm_mul_le ((one_le_div ht).mpr h) (by positivity) (by positivity)
    (by simp) _ _

theorem trace_le_sx [Nonempty ι] (A : Op ι) : ‖A.trace‖ ≤ sx 1 A := by
  simpa only [Matrix.one_mul,opNorm_one,one_mul,sx_one] using
    norm_trace_mul_le_opNorm_mul_trNorm (1 : Op ι) A

theorem trace_pair_le [Nonempty ι] {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (A B : Op ι) : ‖trace (A*B)‖ ≤ sx (1-x) A * sx x B := by
  apply (trace_le_sx _).trans
  simpa only [sub_add_cancel] using sx_mul (sub_nonneg.mpr hx') hx (by linarith) A B

theorem sx_svd (x : ℝ) {U V : Op ι} (hu : U ∈ unitaryGroup ι ℂ)
    (hv : V ∈ unitaryGroup ι ℂ) (d : ι → ℂ) :
    sx x (U * diagonal d * Vᴴ) = sx x (diagonal d) := by
  by_cases h : x = 0
  · rw [h,sx_zero,sx_zero,opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),
      opNorm_mul_unitary_left hu]
  rw [sx,sx,if_neg h,if_neg h,schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hv),
    schattenNorm_unitary_mul_left hu]

theorem unitary_submatrix (e : κ ≃ ι) {U : Op ι} (h : U ∈ unitaryGroup ι ℂ) :
    U.submatrix e e ∈ unitaryGroup κ ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_submatrix, submatrix_mul_equiv,
    unitaryGroup_conjTranspose_mul h, submatrix_one_equiv]

theorem sx_relabel (x : ℝ) (A : Op ι) (e : κ ≃ ι) : sx x (A.submatrix e e) = sx x A := by
  obtain ⟨U,V,hu,hv,he⟩ := exists_svd A
  let d := fun i => (singVals A i : ℂ)
  generalize hd : d = c
  change A = U * diagonal d * Vᴴ at he
  rw [hd] at he
  rw [he, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e,
    submatrix_diagonal_equiv, ← conjTranspose_submatrix,
    sx_svd _ (unitary_submatrix e hu) (unitary_submatrix e hv), sx_svd _ hu hv]
  by_cases hz : x = 0
  · rw [hz,sx_zero,sx_zero,opNorm_diagonal,opNorm_diagonal]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun i => norm_le_pi_norm c (e i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      simpa using norm_le_pi_norm (c ∘ e) (e.symm j)
  rw [sx,sx,if_neg hz,if_neg hz,schattenNorm_diagonal,schattenNorm_diagonal]
  exact congrArg (fun a : ℝ => a ^ (1/(1/x))) (e.sum_comp (fun i => ‖c i‖ ^ (1/x)))

theorem sx_kron_pos {x : ℝ} (hx : 0 < x) (A : Op ι) (B : Op κ) :
    sx x (matKron A B) = sx x A * sx x B := by
  obtain ⟨U,V,hu,hv,he⟩ := exists_svd A
  obtain ⟨S,T,hs,ht,hf⟩ := exists_svd B
  let a := fun i => (singVals A i : ℂ)
  let b := fun i => (singVals B i : ℂ)
  have h (c : ι → ℂ) (d : κ → ℂ) :
      sx x (matKron (diagonal c) (diagonal d)) = sx x (diagonal c) * sx x (diagonal d) := by
    rw [matKron_diagonal,sx_pos hx,sx_pos hx,sx_pos hx,schattenNorm_diagonal,
      schattenNorm_diagonal,schattenNorm_diagonal,Fintype.sum_prod_type]
    simp only [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),← Finset.mul_sum,
      ← Finset.sum_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [he,hf,← matKron_mul,← matKron_mul,← matKron_conjTranspose,
    sx_svd _ hu hv,sx_svd _ hs ht]
  calc
    _ = sx x (matKron (diagonal a) (diagonal b)) := by
      rw [matKron_diagonal,sx_svd _ (matKron_unitary hu hs) (matKron_unitary hv ht)]
    _ = _ := h _ _

theorem op_kron_le (A : Op ι) (B : Op κ) :
    opNorm (matKron A B) ≤ opNorm A * opNorm B := by
  obtain ⟨U,V,hu,hv,he⟩ := exists_svd A
  obtain ⟨S,T,hs,ht,hf⟩ := exists_svd B
  rw [he,hf,← matKron_mul,← matKron_mul,← matKron_conjTranspose,
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose (matKron_unitary hv ht)),
    opNorm_mul_unitary_left (matKron_unitary hu hs),
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),opNorm_mul_unitary_left hu,
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose ht),opNorm_mul_unitary_left hs,
    matKron_diagonal, opNorm_diagonal,opNorm_diagonal,opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm (fun j => (singVals A j : ℂ)) i.1)
    (norm_le_pi_norm (fun j => (singVals B j : ℂ)) i.2) (norm_nonneg _) (norm_nonneg _)

theorem unitBall.kron {x : ℝ} (hx : 0 ≤ x) {A : Op ι} {B : Op κ}
    (ha : unitBall x A) (hb : unitBall x B) : unitBall x (matKron A B) := by
  rw [unitBall_iff] at ha hb ⊢
  apply le_trans _ (mul_le_one₀ ha (sx_nonneg _ _) hb)
  rcases hx.eq_or_lt with e|e
  · rw [← e,sx_zero,sx_zero,sx_zero]; exact op_kron_le _ _
  exact (sx_kron_pos e _ _).le

theorem sx_single (x : ℝ) (hx : 0 ≤ x) (i j : ι) :
    sx x (Matrix.single i j (1:ℂ)) = 1 := by
  let A := Matrix.single i j (1:ℂ)
  let B := Matrix.single j j (1:ℂ)
  have h : Aᴴ * A = Bᴴ * B := by simp [A,B]
  have he : B = diagonal (fun k => if k = j then 1 else 0) := by
    ext k l
    by_cases hk : k = j <;> by_cases hl : l = j <;>
      simp_all [B, Matrix.single_apply, Matrix.diagonal_apply] <;> grind
  have hAB : sx x A = sx x B := by
    rcases hx.eq_or_lt with e|e
    · rw [← e,sx_zero,sx_zero]
      have e' := congrArg opNorm h
      rw [opNorm_conjTranspose_mul_self,opNorm_conjTranspose_mul_self] at e'
      nlinarith [opNorm_nonneg A,opNorm_nonneg B]
    · rw [sx_pos e,sx_pos e]
      unfold schattenNorm singVals
      simp only [h]
  change sx x A = _
  rw [hAB,he]
  rcases hx.eq_or_lt with e|e
  · rw [← e,sx_zero,opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_) ?_
    · split <;> simp
    · simpa using norm_le_pi_norm (fun k => if k = j then (1:ℂ) else 0) j
  · rw [sx_pos e,schattenNorm_diagonal, sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk, Real.zero_rpow (inv_ne_zero e.ne')]
    · simp

end JointAreaLaws
