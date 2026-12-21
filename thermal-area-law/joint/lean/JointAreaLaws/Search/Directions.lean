import JointAreaLaws.Search.Local
import JointAreaLaws.Cells.Mirror

/-! A real spanning family of Hermitian directions with entries in the half-integer Gaussian grid. Subtracting a fixed diagonal entry removes the scalar degree of freedom. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells
variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

abbrev Dir (T : Type) := T × T × Phase
def reflect (i : Dir T) := (mirror i.1 i.2.1 i.2.2).op
def coeff (M : Op T) (i : Dir T) := M i.1 i.2.1 * coefficient i.1 i.2.1 i.2.2
def trim (o : T) (M : Op T) := M - M o o • (1:Op T)

omit [Fintype T] [DecidableEq T] [Nonempty T] in
theorem diag_star {M : Op T} (h : M.IsHermitian) (o : T) : star (M o o) = M o o :=
  congrArg (fun A : Op T => A o o) h.eq

omit [Fintype T] [Nonempty T] in
theorem trim_adj {M : Op T} (h : M.IsHermitian) (o : T) : (trim o M).IsHermitian :=
  h.sub (isHermitian_one.smul (show IsSelfAdjoint (M o o) from diag_star h _))

theorem trim_norm (M : Op T) (o : T) : ‖trim o M‖ ≤ 2*‖M‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_one,mul_one]
  linarith [entry_le_norm M o o]

omit [Fintype T] [Nonempty T] in
theorem pinned (M : Op T) (o : T) : trim o M o o = 0 := by simp [trim]

def basic (o : T) : Mesh (Dir T) T where
  gen i := (1/2:ℂ) • trim o (reflect i)
  herm i := (trim_adj (mirror i.1 i.2.1 i.2.2).adj o).smul (by simp [IsSelfAdjoint])
  unit i := by
    rw [norm_smul]
    have h := trim_norm (reflect i) o
    rw [reflect,Wire.Control.norm] at h
    norm_num
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by norm_num)
  pin := o
  zero i := by simp [pinned]

omit [Fintype T] [Nonempty T] in
theorem coeff_bound (M : Op T) (i : Dir T) :
    |2*(coeff M i).re| ≤ 2*‖M i.1 i.2.1‖ := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  rw [coeff,norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (coefficient_norm _ _ _)

omit [Nonempty T] in
theorem reflect_sum (M : Op T) : ∑ i,coeff M i • reflect i = M := by
  have he (a b : T) :
      (∑ k : Phase,coeff M (a,b,k) • reflect (a,b,k)) = M a b • Matrix.single a b 1 := by
    rw [← mirror_sum,Finset.smul_sum]
    simp only [smul_smul,reflect,coeff]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := T) (α₂ := Phase),he]
  ext i j;simp [Matrix.sum_apply,Matrix.single_apply,ite_and]

omit [Nonempty T] in
theorem herm_sum (M : Op T) (h : M.IsHermitian) :
    ∑ i,((coeff M i).re:ℂ) • reflect i = M := by
  let U i := coeff M i • reflect i
  have he (i : Dir T) :
      ((coeff M i).re:ℂ) • reflect i = (1/2:ℂ) • (U i + (U i)ᴴ) := by
    have hz (z : ℂ) : (1/2:ℂ)*(z + star z) = (z.re:ℂ) := by
      rw [Complex.star_def,Complex.add_conj];push_cast;ring
    rw [show U i = _ from rfl,conjTranspose_smul,show (reflect i)ᴴ = reflect i from
      (mirror i.1 i.2.1 i.2.2).adj,← add_smul,smul_smul,hz]
  have ht : ∑ i,U i = M := reflect_sum _
  simp only [he,← Finset.smul_sum,sum_add_distrib,← conjTranspose_sum,ht,h.eq]
  module

theorem basic_sum (o : T) (M : Op T) (h : M.IsHermitian) (ho : M o o = 0) :
    ∑ i,((2*(coeff M i).re:ℝ):ℂ) • (basic o).gen i = M := by
  have ht : trim o M = M := by rw [trim,ho,zero_smul,sub_zero]
  have he (i : Dir T) :
      ((2*(coeff M i).re:ℝ):ℂ) • (basic o).gen i = trim o (((coeff M i).re:ℂ) • reflect i) := by
    rw [basic,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
      show ∀ z : ℂ,2*z*(1/2) = z by intro z;ring]
    simp only [trim,smul_sub,Matrix.smul_apply,smul_eq_mul,smul_smul]
  have hsum {I : Type} [Fintype I] (f : I → Op T) :
      ∑ i,trim o (f i) = trim o (∑ i,f i) := by
    simp only [trim,Matrix.sum_apply,sum_sub_distrib,Finset.sum_smul]
  simp_rw [he]
  rw [hsum,herm_sum M h,ht]


end JointAreaLaws.Search
