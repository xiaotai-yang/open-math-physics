import JointAreaLaws.Ribbon.Operators

/-! Opening the cyclic trace at a fixed bond. The two boundary matrices select equal labels. Their composition is the trace even if both act on the same site. -/
noncomputable section
namespace JointAreaLaws.Unroll
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {A B : Type} [Fintype A] [DecidableEq A] {n : ℕ}

theorem prod_first [Monoid B] (hn : 0 < n) (L : B) (M : Fin n → B) :
    (List.ofFn fun i => (if i.val=0 then L else 1) * M i).prod = L * (List.ofFn M).prod := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    simp only [Fin.val_zero,if_true,Fin.val_succ,Nat.succ_ne_zero,if_false,one_mul,mul_assoc]

theorem prod_last [Monoid B] (hn : 0 < n) (R : B) (M : Fin n → B) :
    (List.ofFn fun i => M i * (if i.val+1=n then R else 1)).prod = (List.ofFn M).prod * R := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ',List.ofFn_succ',List.prod_concat,List.prod_concat]
    have he (i : Fin n) : ¬i.castSucc.val+1=n+1 := by simp;omega
    simp only [he,if_false,mul_one,Fin.val_last,if_true,mul_assoc]

def cap (A : Type) [DecidableEq A] : Op (A × A) :=
  Matrix.of fun _ b => if b.1=b.2 then 1 else 0
def parallel (M : Op A) := (1 : Op A) ⊗ₖ M

theorem cap_left (M : Op A) (x y : A × A) :
    (cap A * parallel M) x y = M y.1 y.2 := by
  simp [Matrix.mul_apply,cap,parallel,kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul]

theorem cap_right (M : Op A) (x y : A × A) :
    (parallel M * (cap A)ᴴ) x y = M x.2 x.1 := by
  simp [Matrix.mul_apply,cap,parallel,kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite]

theorem cap_pair (M : Op A) (x y : A × A) :
    (cap A * parallel M * (cap A)ᴴ) x y = trace M := by
  rw [Matrix.mul_apply]
  simp only [cap_left]
  simp [Fintype.sum_prod_type,conjTranspose_apply,cap,mul_ite,trace]

def border (i : Fin n) (M : Op A) := (if i.val=0 then cap A else 1) *
  parallel M * (if i.val+1=n then (cap A)ᴴ else 1)

theorem border_product (hn : 0 < n) (M : Fin n → Op A) (x y : A × A) :
    (List.ofFn fun i => border i (M i)).prod x y = trace (List.ofFn M).prod := by
  have he : (List.ofFn fun i => parallel (M i)).prod = parallel (List.ofFn M).prod := by
    have ht := map_list_prod (Cells.rightOp A A) (List.ofFn M)
    rw [List.map_ofFn] at ht
    simpa only [Function.comp_def,Cells.right_eq] using ht.symm
  unfold border
  rw [prod_last hn,prod_first hn,he,cap_pair]

def openEntry (i : Fin n) (M : A → A → Gaussian) (x y : A × A) :=
  if i.val=0 then
    if i.val+1=n then ∑ a,M a a else M y.1 y.2
  else if i.val+1=n then M x.2 x.1 else if x.1=y.1 then M x.2 y.2 else 0

theorem open_eq (i : Fin n) (M : A → A → Gaussian) :
    Ribbon.matrix (openEntry i M) = border i (Ribbon.matrix M) := by
  ext x y
  unfold border
  by_cases h : i.val=0 <;> by_cases he : i.val+1=n
  · rw [if_pos h,if_pos he,cap_pair]
    simp only [Ribbon.matrix,Matrix.of_apply,openEntry,if_pos h,if_pos he,
      Gaussian.sum,Matrix.trace,Matrix.diag_apply]
  · rw [if_pos h,if_neg he,Matrix.mul_one,cap_left]
    simp only [Ribbon.matrix,Matrix.of_apply,openEntry,if_pos h,if_neg he]
  · rw [if_neg h,if_pos he,Matrix.one_mul,cap_right]
    simp only [Ribbon.matrix,Matrix.of_apply,openEntry,if_neg h,if_pos he]
  rw [if_neg h,if_neg he,Matrix.one_mul,Matrix.mul_one]
  simp only [Ribbon.matrix,Matrix.of_apply,openEntry,if_neg h,if_neg he,
    parallel,kroneckerMap_apply,Matrix.one_apply]
  split <;> simp


end JointAreaLaws.Unroll
