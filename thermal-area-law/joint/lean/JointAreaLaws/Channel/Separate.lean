import JointAreaLaws.Channel.Output

/-! Moving the physical cores out of the entire product of short time steps, while retaining the order of all window operations. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n : ℕ}

def zipped (x : I → X) (w : I → Y) (i : I) := (x i,w i)

def fibers (x y : I → X) : Op (I → X × Y) →ₗ[ℂ] Op (I → Y) where
  toFun P := P.submatrix (zipped x) (zipped y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joint (P : Op (I → X)) (Q : Op (I → Y)) :=
  renameOp (Equiv.arrowProdEquivProdArrow _ _ _) (matKron P Q)

def buffer (X : Type) [Fintype X] [DecidableEq X] (Q : Op (I → Y)) :=
  joint (1 : Op (I → X)) Q

theorem fibers_joint (x y : I → X) (P : Op (I → X)) (Q : Op (I → Y)) :
    fibers x y (joint P Q) = P x y • Q := rfl

theorem joint_mul (P P' : Op (I → X)) (Q Q' : Op (I → Y)) :
    joint P Q * joint P' Q' = joint (P*P') (Q*Q') := by
  rw [joint,joint,joint,← map_mul,matKron_mul]

theorem joint_tensor (C : I → Op X) (W : I → Op Y) :
    tensor (fun i => matKron (C i) (W i)) = joint (tensor C) (tensor W) := by
  ext a b
  change (∏ i,C i (a i).1 (b i).1 * W i (a i).2 (b i).2) =
    (∏ i,C i (a i).1 (b i).1) * ∏ i,W i (a i).2 (b i).2
  rw [prod_mul_distrib]

theorem joint_prod (P : Fin n → Op (I → X)) (Q : Fin n → Op (I → Y)) :
    (List.ofFn (fun t => joint (P t) (Q t))).prod =
      joint (List.ofFn P).prod (List.ofFn Q).prod := by
  induction n with
  | zero => simp [joint,matKron_one]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => P i.succ) (fun i => Q i.succ),
      joint_mul,List.ofFn_succ,List.prod_cons,List.ofFn_succ (f := Q),List.prod_cons]

theorem time_tensor (C : I → Fin n → Op X) :
    (List.ofFn (fun t => tensor (fun i => C i t))).prod =
      tensor (fun i => (List.ofFn (C i)).prod) := by
  induction n with
  | zero => simp [tensor_one]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i t => C i t.succ),tensor_mul]
    simp only [List.ofFn_succ (n := n),List.prod_cons]

theorem pure_connect (B : Op (I → Y)) (x y : I → X)
    (C : I → Fin n → Op X) (W : I → Fin n → Op Y) :
    fibers x y (connect (buffer X B) n (fun i => pure (C i) (W i))) =
      connect B n (fun i => output n (x i) (y i) (pure (C i) (W i))) := by
  simp only [output_pure]
  rw [MultilinearMap.map_smul_univ (connect B n)
    (fun i => (List.ofFn (C i)).prod (x i) (y i)) (fun i => tensor (W i))]
  unfold pure buffer
  rw [connect_tensor B W,connect_tensor _ (fun i t => matKron (C i t) (W i t))]
  simp only [joint_tensor,joint_mul,Matrix.one_mul]
  rw [joint_prod _ (fun t => B * tensor (fun i => W i t)),time_tensor C,fibers_joint,tensor_entry]


end JointAreaLaws.Channel
