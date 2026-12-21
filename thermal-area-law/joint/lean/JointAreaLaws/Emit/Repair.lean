import JointAreaLaws.Emit.Tile
import JointAreaLaws.Port.Idle
import JointAreaLaws.Port.Cost
import JointAreaLaws.Numeric.Rounding

/-! Absorbing one arbitrary physical error using the inverse of the inactive transfer entry. This costs two cut labels. -/
noncomputable section
namespace JointAreaLaws.Emit
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port Loop
variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype X] [DecidableEq X] [Nonempty X] {κ : ℝ}

def act (D : Op X) (T : Tile J X) : Tile J X := fun i j => D*T i j

omit [DecidableEq J] [Nonempty J] [DecidableEq X] [Nonempty X] in
theorem act_evaluate (p : Perm I) (D : I → Op X) (T : I → Tile J X) :
    evaluate p (fun i => act (D i) (T i)) = tensor D * evaluate p T := by
  simp only [evaluate,act,Matrix.mul_sum,tensor_mul]

omit [Nonempty J] [Fintype X] [DecidableEq X] [Nonempty X] in
theorem frame (T : Tile J X) (a b j : J) :
    sandwich (Matrix.single a j 1) (Matrix.single j b 1) T = pin a b (T j j) := by
  funext u v;ext x y
  rw [sandwich,of_apply,Numeric.sandwich_eq,Matrix.smul_apply,Matrix.single_apply,pin]
  by_cases hu : u = a ∧ v = b
  · obtain ⟨rfl,rfl⟩ := hu;simp
  simp [hu,show ¬(a = u ∧ b = v) from fun he => hu ⟨he.1.symm,he.2.symm⟩]

omit [Nonempty J] [Fintype X] [DecidableEq X] [Nonempty X] in
theorem select (T : Tile J X) (s : J → ℂ) :
    sandwich (diagonal s) 1 T = fun a b => s a • T a b := by
  funext i j;ext x y
  rw [sandwich,of_apply,Matrix.mul_one,diagonal_mul];rfl

omit [Nonempty J] [Nonempty X] in
theorem repair {T : Tile J X} {j : J} (h : Inverse (T j j) κ)
    (s : J → ℂ) {U : Tile J X} (hu : Emit.atom U) :
    ∃ (L R : Op J) (D : Op X), Switch (diagonal s) L 1 ∧ Switch 1 R 1 ∧
      ‖D‖ ≤ κ ∧ U = act D (sandwich L R T) := by
  obtain ⟨a,b,M,hm,rfl⟩ := hu
  obtain ⟨V,hv,hn⟩ := h
  refine ⟨Matrix.single a j 1,Matrix.single j b 1,M*V,Or.inr ⟨single_unit _ _,le_rfl⟩,
    Or.inr ⟨single_unit _ _,le_rfl⟩,(norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hm).trans hn),?_⟩
  rw [frame]
  funext i k
  rw [pin,act,pin]
  split <;> simp [Matrix.mul_assoc,hv]

variable {p : Perm I} {s : I → J → ℂ} {T U : I → Tile J X} {j : J} {C M t : ℝ}

theorem changed (h : Physical p s T j t C M) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hc : 1 ≤ C) (hm : 0 ≤ M) (hs : ∀ i j,‖s i j‖ ≤ 1)
    (hk : 0 < κ) (hi : ∀ i,Inverse (T i j j) κ)
    (S : Finset I) (hu : ∀ i ∈ S, Emit.atom (U i)) (hg : ∀ i ∉ S,U i = gate s T i) :
    sx t (evaluate p U) ≤ (κ*C^2)^S.card * M := by
  let k i : ℕ := if i ∈ S then 1 else 0
  let b i : ℝ := if i ∈ S then κ else 1
  have he (i : I) : ∃ (L R : Op J) (D : Op X), Switch (diagonal (s i)) L (k i) ∧
      Switch 1 R (k i) ∧ ‖D‖ ≤ b i ∧ U i = act D (sandwich L R (T i)) := by
    by_cases hm' : i ∈ S
    · simp only [k,b,if_pos hm']
      exact repair (hi i) (s i) (hu i hm')
    refine ⟨_,_,1,Or.inl rfl,Or.inl rfl,by simp [b,hm'],?_⟩
    rw [hg _ hm',select];funext a b;rw [act,Matrix.one_mul];rfl
  choose L R D hL hR hD hU using he
  have htensor := tensor_norm b (by intro i;unfold b;split <;> positivity) hD
  have heq : ∏ i,b i = κ^S.card := by
    unfold b;rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [heq] at htensor
  have hc' := h.bound ht hc hm hs hL hR
  have hv : ∑ i,(k i+k i) = 2*S.card := by
    unfold k
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,two_mul]
  rw [hv,pow_mul] at hc'
  rw [funext hU,act_evaluate p D (fun i => sandwich (L i) (R i) (T i)),mul_pow,mul_assoc]
  have hl := sx_mul le_rfl ht (by simpa) (tensor D)
    (evaluate p (fun i => sandwich (L i) (R i) (T i)))
  rw [zero_add,sx_zero] at hl
  exact hl.trans (mul_le_mul htensor hc' (sx_nonneg _ _) (by positivity))


end JointAreaLaws.Emit
