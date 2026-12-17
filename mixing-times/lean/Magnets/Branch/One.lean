import Magnets.Branch.Control

/-! # Tests on a single site with arbitrary complex entries -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

lemma single_site (h : Supported {i.val} A) (p : ‖A‖ ≤ 1) :
    ∃ Y : Op Bool, A = atSite i Y ∧ ∀ x y, ‖Y x y‖ ≤ 1 := by
  classical
  obtain ⟨M,r⟩ := Central.support h (singleton_subset_iff.mpr i.property)
  let Y := renameOp (readBit i.val).symm M
  have e : A = atSite i Y := by
    have u : renameOp (readBit i.val) Y = M := by
      ext x y : 1
      change M ((readBit i.val).symm (readBit i.val x))
        ((readBit i.val).symm (readBit i.val y)) = _
      simp
    rw [atSite,StarAlgHom.comp_apply,u,r]
  refine ⟨Y,e,fun x y => ?_⟩
  let k := fun a : Bool => fun j : Λ => if j=i then a else false
  have v : AgreeOff {i.val} (k x) (k y) := by
    intro j z
    have b : j ≠ i := fun q => z (q ▸ at_self j)
    simp [k,b]
  have w := (entry_le_norm A (k x) (k y)).trans p
  rw [e,atSite_apply,if_pos v] at w
  simpa only [k,ite_true,eq_self] using w

lemma decompose_two (Y : Op Bool) :
    Y = ((Y false false+Y true true)/2) • (1:Op Bool) +
      ((Y false false-Y true true)/2) • pauli 2 +
      ((Y false true+Y true false)/2) • pauli 0 +
      ((Y false true-Y true false)/2) • (pauli 2 * pauli 0) := by
  ext i j : 1
  cases i <;> cases j <;> simp [pauli,Matrix.mul_apply,
    show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] <;> ring

lemma Branch.one (p : Branch s ρ) (h : i ≠ j)
    (a : Supported {i.val} A) (k : ‖A‖ ≤ 1) :
    ‖covariance ρ A (σZ j)‖ ≤ 2*bond s ρ i j := by
  obtain ⟨Y,r,u⟩ := single_site a k
  have e : ‖(Y false false-Y true true)/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith only [norm_sub_le (Y false false) (Y true true),u false false,u true true]
  have f : ‖(Y false true+Y true false)/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith only [norm_add_le (Y false true) (Y true false),u false true,u true false]
  rw [r,decompose_two Y]
  simp only [map_add,map_smul,map_one,map_mul,cov_add,cov_scale,cov_one,mul_zero,zero_add]
  change ‖_ * covariance ρ (σZ i) (σZ j) + _ * covariance ρ (σX i) (σZ j) +
    _ * covariance ρ (J i) (σZ j)‖ ≤ _
  rw [p.jz h,mul_zero,add_zero,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) e).trans (p.zz i j)))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) f).trans (p.xz i j))))

end Magnets.Lee
