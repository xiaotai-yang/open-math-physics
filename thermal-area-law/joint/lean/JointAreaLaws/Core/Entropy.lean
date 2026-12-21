import JointAreaLaws.Core.Compression
import JointAreaLaws.Decode.Robust

/-! A subextensive entropy charge for the whole register core after
reading one occupancy bit per address. -/
noncomputable section
namespace JointAreaLaws.Core
open Matrix Gibbs Real Finset Lower Decode
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {L C I : Type} [Fintype L] [Fintype C] [Fintype I]
  [DecidableEq L] [DecidableEq C] [DecidableEq I]

def penalty (D : Alphabet L C) (x : I → C) := fee I C * (D.junk x:ℝ)

omit [DecidableEq L] in
theorem sector_bound (D : Alphabet L C) {P : Op (I → C)} {t : ℝ} (hp : Smooth univ t P)
    (q : L → Bool) (z : C → Fin (Fintype.card I+1)) :
    ∑ x ∈ (univ.filter fun x : I → C => D.occupied x = q) with D.profile x = z,
      kernel P (penalty D) x ≤
      deficit (fee I C) _ z * exp (15*Fintype.card I/t) := by
  let s := (univ.filter fun x : I → C => D.occupied x = q).filter fun x => D.profile x = z
  have h (x) (hx : x ∈ s) : D.occupied x = q ∧ D.profile x = z :=
    ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩
  have hh := smooth_sector s (fun x hx y hy => D.sector
    ((h _ hx).1.trans (h _ hy).1.symm) ((h _ hx).2.trans (h _ hy).2.symm)) hp
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (show 0 ≤ deficit (fee I C) _ z from (exp_pos _).le))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun x hx => by rw [← (h _ hx).2];rfl)

omit [DecidableEq L] in
theorem conditional_cost (D : Alphabet L C) {P : Op (I → C)} {t : ℝ} (hh : P.IsHermitian)
    (hp : Smooth univ t P) :
    conditionalHeat D.occupied P (penalty D) (1 + 15*Fintype.card I/t) := by
  refine ⟨hh,fun q => ?_⟩
  rw [← Finset.sum_fiberwise _ D.profile]
  apply (sum_le_sum (fun z _ => sector_bound D hp q z)).trans
  rw [← sum_mul,exp_add]
  exact mul_le_mul_of_nonneg_right (deficit_sum I C) (exp_pos _).le

omit [DecidableEq L] in
theorem core_heat [Nonempty C] (D : Alphabet L C) {m n : ℕ} (hm : n+1 = 2^m)
    {t : ℝ} (ht : 0 < t) :
    ∃ K : Op (Register (n+1) C), conditionalHeat D.occupied K (penalty D) (1 + 15*(n+1:ℝ)/t) ∧
      ∀ v, form K v ≤ 8*t*(n+1:ℝ)^2 * form (path n C) v := by
  obtain ⟨K,hk,hs,h⟩ := unsigned_heat (C := C) hm ht
  have hp := conditional_cost D hk hs
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hp
  push_cast at h
  exact ⟨_,hp,h⟩

theorem tensor_exp (I : Type) [Fintype I] [DecidableEq I] (D : Energy C) :
    NormedSpace.exp (-(tensorHeat I D).mat) = tensor (fun _ : I => NormedSpace.exp (-D.mat)) := by
  rw [Energy.exp_diagonalization]
  have he : diagonal (fun x => (exp (-(tensorHeat I D).E x):ℂ)) =
      tensor (fun _ : I => diagonal (fun c => (exp (-D.E c):ℂ))) := by
    rw [tensor_diag (fun (_ : I) c => (exp (-D.E c):ℂ))]
    simp only [tensorHeat,← sum_neg_distrib,exp_sum,Complex.ofReal_prod]
  rw [he]
  simp only [tensorHeat,tensor_star,tensor_mul,Energy.exp_diagonalization]

def parallel (I : Type) (f : C → L) (x : I → C) (i : I) := f (x i)

def total (I : Type) [Fintype I] (p : C → ℝ) (x : I → C) := ∑ i,p (x i)

omit [Fintype L] in
theorem conditional_parallel (I : Type) [Fintype I] [DecidableEq I]
    {f : C → L} {P : Op C} {p : C → ℝ} {a : ℝ} (h : conditionalHeat f P p a) :
    conditionalHeat (parallel I f) (∑ i : I, oneFactor i P) (total I p) (Fintype.card I * a) := by
  let D := Energy.ofHermitian P h.1
  have he : D.mat = P := Energy.ofHermitian_mat _ _
  have hh : (tensorHeat I D).mat = ∑ i : I,oneFactor i P := by rw [tensorHeat_mat,he]
  rw [← hh]
  refine ⟨Energy.hermitian _,fun q => ?_⟩
  have ht := tensor_exp I D
  rw [he] at ht
  have hr (x : C) : (NormedSpace.exp (-P) x x).im = 0 := by
    rw [CkgGap.hermFn_exp_eq_normedExp h.1.neg]
    exact (Complex.nonneg_iff.mp ((CkgGap.hermFn_posDef_exp h.1.neg).posSemidef.diag_nonneg
      (i := x))).2.symm
  have hk (x : I → C) :
      kernel (tensorHeat I D).mat (total I p) x = ∏ i,kernel P p (x i) := by
    simp only [kernel,ht,tensor_entry,total,← sum_neg_distrib,exp_sum,prod_mul_distrib]
    have h₁ (i : I) : NormedSpace.exp (-P) (x i) (x i) =
        ((NormedSpace.exp (-P) (x i) (x i)).re:ℂ) := by
      apply Complex.ext; rfl; rw [hr,Complex.ofReal_im]
    exact congrArg (_ * ·) (by rw [prod_congr rfl (fun i _ => h₁ i),← Complex.ofReal_prod,Complex.ofReal_re])
  have hn (x) : 0 ≤ kernel P p x := by
    rw [kernel,CkgGap.hermFn_exp_eq_normedExp h.1.neg]
    exact mul_nonneg (exp_pos _).le (Complex.nonneg_iff.mp
      (CkgGap.hermFn_posDef_exp h.1.neg).posSemidef.diag_nonneg).1
  have e (x : I → C) : (if parallel I f x = q then ∏ i,kernel P p (x i) else 0) =
      ∏ i, (if f (x i) = q i then kernel P p (x i) else 0) := by
    by_cases heq : parallel I f x = q
    · rw [if_pos heq]
      exact prod_congr rfl fun i _ => (if_pos (show f (x i) = q i from congrFun heq i)).symm
    obtain ⟨i,hi⟩ := Function.ne_iff.mp heq
    rw [if_neg heq,prod_eq_zero (mem_univ i) (if_neg hi)]
  simp only [sum_filter,hk,e]
  rw [← Fintype.prod_sum (κ := fun _ => C) (fun i x => if f x = q i then kernel P p x else 0),
    exp_nat_mul,← card_univ (α := I),← prod_const]
  apply prod_le_prod
  · exact fun _ _ => sum_nonneg fun _ _ => by split;exact hn _;exact le_rfl
  · intro i _;rw [← sum_filter];exact h.2 _

end JointAreaLaws.Core
