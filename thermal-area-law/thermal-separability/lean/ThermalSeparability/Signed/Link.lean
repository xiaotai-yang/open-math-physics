import ThermalSeparability.Signed.Bounds

/-! The link product contracts a common Choi leg. With these conventions
the matrix on the right is the ordinary unnormalized Choi matrix. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B C D : Type}

def link [Fintype B] (X : Op (A × B)) (Y : Op (B × C)) : Op (A × C) :=
  Matrix.of fun i j => ∑ b, ∑ d, X (i.1,b) (j.1,d) * Y (b,i.2) (d,j.2)

def pull [Fintype C] (Y : Op (B × C)) (M : Op (A × C)) : Op (A × B) :=
  Matrix.of fun i j => ∑ c, ∑ d, M (i.1,c) (j.1,d) * Y (j.2,d) (i.2,c)

theorem link_left_sub [Fintype B] (X Z : Op (A × B)) (Y : Op (B × C)) :
    link (X-Z) Y = link X Y - link Z Y := by
  ext i j : 1
  simp [link,sub_mul,sum_sub_distrib]

theorem link_right_sub [Fintype B] (X : Op (A × B)) (Y Z : Op (B × C)) :
    link X (Y-Z) = link X Y - link X Z := by
  ext i j : 1
  simp [link,mul_sub,sum_sub_distrib]

theorem link_left_add [Fintype B] (X Z : Op (A × B)) (Y : Op (B × C)) :
    link (X+Z) Y = link X Y + link Z Y := by
  ext i j : 1
  simp [link,add_mul,sum_add_distrib]

theorem link_right_add [Fintype B] (X : Op (A × B)) (Y Z : Op (B × C)) :
    link X (Y+Z) = link X Y + link X Z := by
  ext i j : 1
  simp [link,mul_add,sum_add_distrib]

theorem link_hermitian [Fintype B] {X : Op (A × B)} {Y : Op (B × C)}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) : (link X Y).IsHermitian := by
  ext i j : 1
  rw [conjTranspose_apply]
  simp only [link,of_apply,star_sum,StarMul.star_mul, hx.apply,hy.apply]
  rw [sum_comm]
  simp only [mul_comm]

theorem pull_hermitian [Fintype C] {Y : Op (B × C)} {M : Op (A × C)}
    (hy : Y.IsHermitian) (hm : M.IsHermitian) : (pull Y M).IsHermitian := by
  ext i j : 1
  rw [conjTranspose_apply]
  simp only [pull,of_apply,star_sum,StarMul.star_mul,hy.apply,hm.apply]
  rw [sum_comm]
  simp only [mul_comm]

theorem pull_pt [Fintype C] (Y : Op (B × C)) (M : Op (A × C)) :
    pt (pull Y M) = pull (ptRight Y) Mᵀ := by
  ext i j : 1
  simp only [pt,pull,ptRight,transpose_apply,of_apply]
  rw [sum_comm]

variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem pull_eq (X : Op (A × B)) (Y : Op (B × C)) (M : Op (A × C)) :
    trace (pull Y M * X) = trace (M * link X Y) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,link,pull,of_apply,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset C))]
  simp_rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset C))]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset C))]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))]
  simp only [mul_left_comm,mul_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem link_pos {X : Op (A × B)} {Y : Op (B × C)} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (link X Y).PosSemidef := by
  obtain ⟨P,rfl⟩ := psd_gram hx
  obtain ⟨Q,rfl⟩ := psd_gram hy
  let V : Matrix ((A × B) × (B × C)) (A × C) ℂ :=
    Matrix.of fun i j => ∑ b, P i.1 (j.1,b) * Q i.2 (b,j.2)
  have he : link (Pᴴ*P) (Qᴴ*Q) = Vᴴ*V := by
    ext i j : 1
    simp only [link,Matrix.mul_apply,Matrix.conjTranspose_apply,V,of_apply,star_sum,
      StarMul.star_mul, Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset (B × C)))]
    simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset (A × B)))]
    simp only [mul_assoc,mul_left_comm,mul_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem trace_link (X : Op (A × B)) (Y : Op (B × C)) :
    trace (link X Y) = trace ((matPtrace1 X)ᵀ * matPtrace2 Y) := by
  simp only [trace,diag_apply,link,of_apply,matPtrace1,matPtrace2,transpose_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset C))]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))]
  rw [sum_comm (s := (univ : Finset C)) (t := (univ : Finset A))]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun c _ => sum_comm

theorem link_first_bound {X : Op (A × B)} {Y : Op (B × C)}
    {S : Op (B × C)} (hc : Covers S Y) (hs : matPtrace2 S ≤ 1)
    (hx : X.PosSemidef) : trNorm (link X Y) ≤ X.trace.re := by
  have hd : Covers (link X S) (link X Y) :=
    ⟨Matrix.le_iff.mpr (by rw [← link_right_sub];exact link_pos hx hc.minus),
     Matrix.le_iff.mpr (by rw [sub_neg_eq_add,←link_right_add];exact link_pos hx hc.plus)⟩
  exact hd.trace.trans (by
    rw [trace_link]
    exact (trace_against_unit (posSemidef_matPtrace1 hx).transpose hs).trans_eq
      (by rw [trace_transpose,trace_matPtrace1]))

theorem link_second_bound {X : Op (A × B)} {Y : Op (B × C)}
    (hx : X.PosSemidef) (hs : matPtrace1 X ≤ 1) (hy : Y.IsHermitian) :
    trNorm (link X Y) ≤ trNorm Y := by
  have ha := abs_cover hy
  have hc : Covers (link X (matAbs Y)) (link X Y) :=
    ⟨Matrix.le_iff.mpr (by rw [←link_right_sub];exact link_pos hx ha.minus),
     Matrix.le_iff.mpr (by rw [sub_neg_eq_add,←link_right_add];exact link_pos hx ha.plus)⟩
  have hm : (matPtrace1 X)ᵀ ≤ 1 := by
    have he := (Matrix.le_iff.mp hs).transpose
    rwa [transpose_sub,transpose_one,←Matrix.le_iff] at he
  apply hc.trace.trans
  rw [trace_link,trace_mul_comm]
  exact (trace_against_unit (posSemidef_matPtrace2 (matAbs_posSemidef Y)) hm).trans_eq
    (by rw [trace_matPtrace2,←trNorm_eq_trace_matAbs,Complex.ofReal_re])

end ThermalSeparability
