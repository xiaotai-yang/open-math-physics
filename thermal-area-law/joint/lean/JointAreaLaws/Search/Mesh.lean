import JointAreaLaws.Search.Convex

/-! Integer coordinates and a fixed stencil of positive and negative moves. Anchoring one diagonal fixes the scalar ambiguity of boundary potentials. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

abbrev Counts (I : Type) := I → ℤ
def changeAt (x : Counts I) (i : I) (n : ℤ) := Function.update x i (x i+n)
def neighbors (idx : List I) (x : Counts I) :=
  (idx.map fun i => changeAt x i 1) ++ (idx.map fun i => changeAt x i (-1))

omit [Fintype I] in
theorem menu_size (idx : List I) (x : Counts I) :
    (neighbors idx x).length = 2*idx.length := by simp [neighbors,two_mul]

structure Mesh (I T : Type) [Fintype T] [DecidableEq T] where
  gen : I → Op T
  herm : ∀ i,(gen i).IsHermitian
  unit : ∀ i,‖gen i‖ ≤ 1
  pin : T
  zero : ∀ i,gen i pin pin = 0

namespace Mesh
variable (P : Mesh I T)

def point (h : ℝ) (x : Counts I) := ∑ i, ((h:ℂ)*x i) • P.gen i

omit [DecidableEq I] in
theorem hermitian (h : ℝ) (x : Counts I) : (P.point h x).IsHermitian := by
  simp only [point,IsHermitian,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,map_mul,Complex.conj_ofReal,map_intCast,fun i => (P.herm i).eq]

omit [DecidableEq I] in
theorem anchor (h : ℝ) (x : Counts I) : P.point h x P.pin P.pin = 0 := by
  simp only [point,Matrix.sum_apply,Matrix.smul_apply,P.zero,smul_zero,sum_const_zero]

omit [DecidableEq I] in
theorem origin (h : ℝ) : P.point h 0 = 0 := by simp [point]

theorem update (h : ℝ) (x : Counts I) (i : I) (n : ℤ) :
    P.point h (changeAt x i n) = P.point h x + (h*n:ℂ) • P.gen i := by
  have he (j : I) : ((h:ℂ)*changeAt x i n j) • P.gen j =
      ((h:ℂ)*x j) • P.gen j + if i = j then (h*n:ℂ) • P.gen i else 0 := by
    by_cases hu : i = j
    · subst j;simp [changeAt,mul_add,add_smul]
    simp [changeAt,Function.update_of_ne (Ne.symm hu),hu]
  simp only [point,he,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

def Represents (V : Op T) :=
  ∀ (h : ℝ) (x : Counts I),∃ z : I → ℝ,
    (∀ i,|z i| ≤ 2*‖V-P.point h x‖) ∧ V-P.point h x = ∑ i,(z i:ℂ) • P.gen i

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty T] [Nonempty A] [Nonempty B] {L : Op (A × T)} {R : Op (B × T)} {h : ℝ}

def objective (L : Op (A × T)) (R : Op (B × T)) (h : ℝ) (x : Counts I) :=
  loss L R (P.point h x)

theorem pinned_bound (hl : L.IsHermitian) (hr : R.IsHermitian) (D : Energy A) (G : Energy B)
    (o : T) (V : Op T) (hv : V.IsHermitian) (ho : V o o = 0)
    (hx : loss L R V ≤ loss L R 0) : ‖V‖ ≤ 2*radius L R D G := by
  obtain ⟨c,hc⟩ := span_bound hv
  have he := separated hl D hv
  have hf := separated hr G hv.neg
  have hd := separated hl D (isHermitian_zero (n := T) (α := ℂ))
  have hg := separated hr G (isHermitian_zero (n := T) (α := ℂ))
  have hz : pressure (0:Op T) = log (Fintype.card T) := by
    simpa only [zeroEnergy_mat,zeroEnergy_Z] using logZ (zeroEnergy T)
  have hh : ‖V-(c:ℂ) • 1‖ ≤ radius L R D G := by
    unfold loss at hx;rw [neg_zero] at hx;unfold radius
    linarith [(abs_le.mp he).1,(abs_le.mp hf).1,(abs_le.mp hd).2,(abs_le.mp hg).2]
  have hi := entry_le_norm (V-(c:ℂ) • 1) o o
  rw [Matrix.sub_apply,Matrix.smul_apply,ho,one_apply_eq,smul_eq_mul,mul_one,
    zero_sub,norm_neg] at hi
  have hu := norm_add_le (V-(c:ℂ) • 1) ((c:ℂ) • (1:Op T))
  rw [sub_add_cancel,norm_smul,norm_one,mul_one] at hu;linarith

omit [DecidableEq I] in
theorem bounded (hl : L.IsHermitian) (hr : R.IsHermitian) (D : Energy A) (G : Energy B)
    {x : Counts I} (hx : P.objective L R h x ≤ P.objective L R h 0) :
    ‖P.point h x‖ ≤ 2 * radius L R D G := by
  rw [objective,objective,origin] at hx
  exact pinned_bound hl hr D G P.pin _ (P.hermitian _ _) (P.anchor _ _) hx

theorem neighbor_bound (hl : L.IsHermitian) (hr : R.IsHermitian) (D : Energy A) (G : Energy B)
    (idx : List I) (hh : 0 < h) (hh' : h ≤ 1)
    {x : Counts I} (hx : P.objective L R h x ≤ P.objective L R h 0)
    {y : Counts I} (hy : y = x ∨ y ∈ neighbors idx x) :
    ‖P.point h y‖ ≤ 2 * radius L R D G + 1 := by
  have he := P.bounded hl hr D G hx
  rcases hy with rfl|hy
  · linarith
  unfold neighbors at hy;rw [List.mem_append] at hy
  rcases hy with hy|hy <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy <;>
    rw [update] <;> apply (norm_add_le _ _).trans <;> apply add_le_add he
  all_goals
    simp only [norm_smul,Int.cast_one,Int.cast_neg,norm_mul,norm_neg,norm_one,mul_one,
      Complex.norm_real,Real.norm_of_nonneg hh.le]
    exact (mul_le_of_le_one_right hh.le (P.unit i)).trans hh'

end Mesh

end JointAreaLaws.Search
