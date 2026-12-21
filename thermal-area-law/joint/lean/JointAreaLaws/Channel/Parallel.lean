import JointAreaLaws.Channel.Circuit

/-! Interleaving time and space factors through independent contractions of the buffer histories. -/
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

def acrossTime (n : ℕ) (e : X ≃ Y) : (Fin n → X) ≃ (Fin n → Y) :=
  piCongrRight (fun _ => e)

theorem stack_rename (e : X ≃ Y) (P : Op (Fin n → Y)) :
    stack (renameOp (acrossTime n e) P) = renameOp e (stack P) := by
  suffices (stack.comp (renameOp (acrossTime n e)).toLinearMap) =
      (renameOp e).toLinearMap.comp stack from DFunLike.congr_fun this P
  apply tensor_ext
  intro A
  have he : renameOp (acrossTime n e) (tensor A) = tensor (fun t => renameOp e (A t)) := by
    ext x y;rfl
  change stack (renameOp _ (tensor A)) = renameOp e (stack (tensor A))
  rw [he,stack_tensor,stack_tensor,map_list_prod,List.map_ofFn];rfl

theorem tensor_test {T : Type} [AddCommGroup T] [Module ℂ T]
    (L R : MultilinearMap ℂ (fun _ : I => Op (Fin n → X)) T)
    (h : ∀ A : I → Fin n → Op X, L (fun i => tensor (A i)) = R (fun i => tensor (A i))) (F) :
    L F = R F := by
  have he : F = fun i => ∑ a,∑ b, F i a b • Matrix.single a b (1:ℂ) := by
    funext i;simp only [Matrix.smul_single,smul_eq_mul,mul_one,← matrix_eq_sum_single]
  rw [he]
  let g i a := ∑ b,F i a b • Matrix.single a b (1:ℂ)
  rw [L.map_sum (α := fun _ => Fin n → X) g,R.map_sum (α := fun _ => Fin n → X) g]
  refine sum_congr rfl fun a _ => ?_
  let k i b := F i (a i) b • Matrix.single (a i) b (1:ℂ)
  unfold g
  rw [L.map_sum (α := fun _ => Fin n → X) k,R.map_sum (α := fun _ => Fin n → X) k]
  refine sum_congr rfl fun b _ => ?_
  unfold k
  rw [L.map_smul_univ (fun i => F i (a i) (b i)) (fun i => Matrix.single (a i) (b i) 1),
    R.map_smul_univ (fun i => F i (a i) (b i)) (fun i => Matrix.single (a i) (b i) 1)]
  have hunit (i : I) := (tensor_unit (a i) (b i)).symm
  simp only [hunit]
  exact congrArg _ (h (fun i j => Matrix.single (a i j) (b i j) 1))

def parallel (n : ℕ) (B : Op X) : Op (Fin n → X) →ₗ[ℂ] Op X :=
  stack.comp (LinearMap.mulLeft ℂ (tensor (fun _ : Fin n => B)))

theorem parallel_tensor (B : Op X) (F : Fin n → Op X) :
    parallel n B (tensor F) = (List.ofFn (fun t => B * F t)).prod := by
  change stack (tensor _ * tensor F) = _
  rw [tensor_mul,stack_tensor]

theorem together (B : I → Op X) (F : I → Op (Fin n → X)) :
    connect (tensor B) n F = tensor (fun i => parallel n (B i) (F i)) := by
  refine tensor_test (connect (tensor B) n) (bundle.compLinearMap (fun i => parallel n (B i))) ?_ F
  intro A
  rw [connect_tensor,MultilinearMap.compLinearMap_apply]
  simp only [tensor_mul,parallel_tensor]
  exact time_tensor (fun i t => B i * A i t)

theorem interlace (e : (I → X) ≃ (I → Y)) (B : Op (I → Y)) (F : I → Op (Fin n → X))
    (G : I → Op (Fin n → Y))
    (h : renameOp (swapTime I n X) (tensor F) =
      renameOp (acrossTime n e) (renameOp (swapTime I n Y) (tensor G))) :
    connect (renameOp e B) n F = renameOp e (connect B n G) := by
  have he : tensor (fun _ : Fin n => renameOp e B) =
      renameOp (acrossTime n e) (tensor (fun _ : Fin n => B)) := by ext;rfl
  change stack (tensor _ * renameOp _ (tensor F)) =
    renameOp e (stack (tensor _ * renameOp _ (tensor G)))
  rw [h,he,← map_mul,stack_rename]


end JointAreaLaws.Channel
