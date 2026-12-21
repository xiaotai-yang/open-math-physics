import JointAreaLaws.Process.Weak

/-! A universal linear contraction of histories and the space-time interchange identity. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [AddCommGroup Y] [Module ℂ Y] {n : ℕ}

def contract (F : MultilinearMap ℂ (fun _ : I => Op X) Y) :
    Op (I → X) →ₗ[ℂ] Y where
  toFun M := ∑ x,∑ y, M x y • F (fun i => Matrix.single (x i) (y i) 1)
  map_add' M N := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply,smul_smul,RingHom.id_apply,Finset.smul_sum,smul_eq_mul]

theorem contract_tensor (F : MultilinearMap ℂ (fun _ : I => Op X) Y) (A : I → Op X) :
    contract F (tensor A) = F A := by
  have he : A = fun i => ∑ a,∑ b, (A i a b) • Matrix.single a b (1:ℂ) := by
    funext i
    simp only [Matrix.smul_single,smul_eq_mul,mul_one,← matrix_eq_sum_single]
  conv => rhs;rw [he]
  rw [F.map_sum (α := fun _ => X) (g := fun i a => ∑ b, (A i a b) • Matrix.single a b (1:ℂ))]
  change (∑ x, ∑ y, tensor A x y • _) = _
  refine sum_congr rfl fun x _ => ?_
  rw [F.map_sum (α := fun _ => X) (g := fun i b => (A i (x i) b) • Matrix.single (x i) b (1:ℂ))]
  exact sum_congr rfl fun y _ => (F.map_smul_univ (fun i => A i (x i) (y i))
    (fun i => Matrix.single (x i) (y i) 1)).symm

theorem tensor_ext {f g : Op (I → X) →ₗ[ℂ] Y}
    (h : ∀ A : I → Op X,f (tensor A) = g (tensor A)) : f = g := by
  have e : f.compMultilinearMap bundle = g.compMultilinearMap bundle :=
    MultilinearMap.ext fun A => h A
  have hc (L : Op (I → X) →ₗ[ℂ] Y) : contract (L.compMultilinearMap bundle) = L := by
    have ht (x y : I → X) :
        tensor (fun i => Matrix.single (x i) (y i) (1:ℂ)) = Matrix.single x y 1 := by
      ext a b
      rw [tensor_entry]
      by_cases h : x = a ∧ y = b
      · obtain ⟨rfl,rfl⟩ := h;simp
      have hh : ∃ i, ¬(x i = a i ∧ y i = b i) := by
        by_contra! hh;exact h ⟨funext fun i => (hh i).1,funext fun i => (hh i).2⟩
      obtain ⟨i,hi⟩ := hh
      rw [Matrix.single_apply,if_neg h]
      exact prod_eq_zero (mem_univ i) (by rw [Matrix.single_apply,if_neg hi])
    refine LinearMap.ext fun A => ?_
    change (∑ x, ∑ y, A x y • L (tensor (fun i => Matrix.single (x i) (y i) 1))) = _
    simp only [ht,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one,← map_sum,← matrix_eq_sum_single]
  rw [← hc f,← hc g,e]

def stack : Op (Fin n → X) →ₗ[ℂ] Op X :=
  contract (MultilinearMap.mkPiAlgebraFin ℂ n (Op X))

theorem stack_tensor (A : Fin n → Op X) :
    stack (tensor A) = (List.ofFn A).prod :=
  contract_tensor _ _

def swapTime (I : Type) (n : ℕ) (X : Type) :
    (Fin n → I → X) ≃ (I → Fin n → X) := piComm (fun _ _ => X)

theorem tensor_swap (A : I → Fin n → Op X) :
    renameOp (swapTime I n X) (tensor (fun i => tensor (A i))) =
      tensor (fun t : Fin n => tensor (fun i => A i t)) := by
  ext x y
  change tensor _ (fun i t => x t i) (fun i t => y t i) = _
  simp only [tensor_entry]
  rw [prod_comm]

def connect (B : Op (I → X)) (n : ℕ) :
    MultilinearMap ℂ (fun _ : I => Op (Fin n → X)) (Op (I → X)) :=
  (stack.comp ((LinearMap.mulLeft ℂ (tensor (fun _ : Fin n => B))).comp
    (renameOp (swapTime I n X)).toLinearMap)).compMultilinearMap bundle

theorem connect_tensor (B : Op (I → X)) (A : I → Fin n → Op X) :
    connect B n (fun i => tensor (A i)) =
      (List.ofFn (fun t : Fin n => B * tensor (fun i => A i t))).prod := by
  change stack (tensor _ * renameOp (swapTime I n X) (tensor _)) = _
  rw [tensor_swap,tensor_mul,stack_tensor]


end JointAreaLaws.Process
