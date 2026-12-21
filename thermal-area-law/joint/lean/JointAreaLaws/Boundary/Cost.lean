import JointAreaLaws.Boundary.Square

/-! Comparing a squared transfer with broken virtual bonds to the partition function of the original query. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Process Kernel Loop
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d : ℕ} [NeZero d]
    {E : Finset I → Energy (I → X × Y × Z)} {P : I → Data d J X Y Z}
    {p : Perm I} {B : I → Op (Z × Y)} {z : ℂ} {r c w : ℝ}

def Capacity (p : Perm I) (T : I → Op J) (j : J) (C M : ℝ) :=
  ∀ (S : Finset I) (a b : I → J), ‖value p (broken p S j a b T)‖ ≤ C^S.card*M

theorem upward (s : Finset I) : Upward (upper s) :=
  fun _ hf _ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.trans subset_union_left⟩

theorem Stable.half (h : Stable n p B P E z r c) (ht : ticks n*z.re = 1/2)
    (j : J) {S F : Finset I} (hf : S ⊆ F) (a b : I → Bool × J) :
    matHsNorm (evaluate p (openFlag p S F j a b (tables n p B P j))) ≤
      (c^3)^S.card * envelope E (1/2) r F := by
  have hu := h.bound j hf a b
  rwa [ht,sx_half] at hu

theorem Stable.masked_bound (h : Stable n p B P E z r c) (ht : ticks n*z.re = 1/2)
    (hw : 0 < w) (he : Fintype.card I*(r/w) ≤ 1)
    (j : J) (s S : Finset I) (a b : I → Double J) :
    ‖value p (masked p s S w j a b (tables n p B P j))‖ ≤
      ((c^3)^2)^S.card * ((exp 2)^2 * total w E (upper s)) := by
  have hc := zero_le_one.trans h.one
  rw [masked_value]
  apply (norm_sum_le _ _).trans
  have hr := average E h.nn hw he (upward s)
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [Finset.mul_sum]
  have hi : upper (s ∪ S) ⊆ upper s :=
    fun _ hf => mem_filter.mpr ⟨mem_univ _,subset_union_left.trans (mem_filter.mp hf).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => mul_nonneg
    (by positivity) (sq_nonneg _)))
  apply sum_le_sum
  intro F hF
  have hu : S ⊆ F := subset_union_right.trans (mem_filter.mp hF).2
  have hp := mul_nonneg (by positivity : 0 ≤ (c^3)^S.card) (envelope_nn E (1/2) h.nn F)
  rw [Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have ht' := norm_trace_mul_le_hsNorm
    (evaluate p (openFlag p S F j (front a) (front b) (tables n p B P j)))ᴴ
    (evaluate p (openFlag p S F j (rear a) (rear b) (tables n p B P j)))
  rw [matHsNorm_conjTranspose] at ht'
  have hu' := ht'.trans (mul_le_mul (h.half ht j hu (front a) (front b))
    (h.half ht j hu (rear a) (rear b)) (matHsNorm_nonneg _) hp)
  refine (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)).trans_eq ?_
  rw [← pow_mul (c^3),Nat.mul_comm 2,pow_mul]
  ring

omit [Fintype J] [DecidableEq J] in
theorem charge (hw : 0 < w) (hw' : w ≤ 1) (s S : Finset I) (b : I → Double J) :
    ‖∏ i,((if i ∈ S then strength w s i (b i).1/w^2 else 1:ℝ):ℂ)‖ ≤
      ((w^2)⁻¹)^S.card := by
  rw [norm_prod]
  have he : ((w^2)⁻¹)^S.card = ∏ i : I,if i ∈ S then (w^2)⁻¹ else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [he]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro i _
  split_ifs with hi
  · have hl : 0 ≤ strength w s i (b i).1 ∧ strength w s i (b i).1 ≤ 1 := by
      unfold strength;split_ifs <;> constructor <;> nlinarith
    rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg hl.1 (sq_nonneg _)),div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hl.2
  simp


end JointAreaLaws.Boundary
