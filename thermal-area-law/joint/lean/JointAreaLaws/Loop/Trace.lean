import JointAreaLaws.Channel.Accuracy

/-! The closed spatial sum is the trace of an ordered product. No special boundary assumption on the matrices is needed. -/
noncomputable section
namespace JointAreaLaws.Loop
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
    {n : ℕ}

def value (p : Perm I) (T : I → Op J) := ∑ f : I → J, ∏ i,T i (f i) (f (p i))

theorem chain_eq (T : Fin n → Op J) (A : Op J) :
    JointAreaLaws.chain T A = (List.ofFn T).prod * A := by
  induction n with
  | zero => simp [JointAreaLaws.chain]
  | succ n ih =>
    rw [JointAreaLaws.chain,List.ofFn_succ,List.prod_cons,Matrix.mul_assoc,ih]

theorem rotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem trace_formula (T : Fin (n+1) → Op J) :
    value (finRotate (n+1)) T = trace (List.ofFn T).prod := by
  let R := fun i : Fin n => T i.castSucc
  have he : (List.ofFn T).prod = transfer 1 R (T (Fin.last n)) := by
    rw [List.ofFn_succ',List.prod_concat,transfer,chain_eq,Matrix.one_mul]
  rw [he,value,Matrix.trace]
  simp only [Matrix.diag_apply,transfer_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [rotate,finRotate_last,sum_ite_eq',mem_univ,if_true,R]

theorem trace_eq (hn : 0 < n) (T : Fin n → Op J) :
    value (finRotate n) T = trace (List.ofFn T).prod := by
  cases n with
  | zero => omega
  | succ n => exact trace_formula _

omit [DecidableEq J] in
theorem products (p : Perm I) (T : I → K → K → Op J) :
    value p (fun i => Matrix.of fun a b : K × J => T i a.1 b.1 a.2 b.2) =
      ∑ s : I → K,value p (fun i => T i (s i) (s (p i))) := by
  let e : (I → K × J) ≃ (I → K) × (I → J) := arrowProdEquivProdArrow _ _ _
  rw [value,← e.symm.sum_comp,Fintype.sum_prod_type]
  rfl

omit [DecidableEq J] in
theorem constants (p : Perm I) (T : I → Op J) (c : I → ℂ) :
    value p (fun i => c i • T i) = (∏ i,c i)*value p T := by
  simp only [value,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,← Finset.mul_sum]


end JointAreaLaws.Loop
