import JointAreaLaws.Replica.Estimate
import JointAreaLaws.Decode.Product

/-! Tensor identities for a replicated slab. A permutation may reconnect the right ends without moving any of the interior sites. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] in
theorem tensor_sum {α : Type} [Fintype α] (f : I → α → Op X) :
    tensor (fun i => ∑ a,f i a) = ∑ a : I → α,tensor (fun i => f i (a i)) := by
  ext x y
  simp only [tensor_entry,Matrix.sum_apply,Fintype.prod_sum]

omit [DecidableEq X] in
theorem tensor_trace (f : I → Op X) : trace (tensor f) = ∏ i, trace (f i) := by
  simp only [trace,tensor_entry,Matrix.diag_apply,Fintype.prod_sum]

def avg (A : Op X) := trace A / Fintype.card X

theorem avg_norm [Nonempty X] (A : Op X) : ‖avg A‖ ≤ opNorm A := by
  have ht : ‖trace A‖ ≤ ∑ _ : X,opNorm A :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => entry_le_norm A i i)
  rw [sum_const,nsmul_eq_mul,card_univ] at ht
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀' (by positivity)]
  exact ht

theorem left_entry (M : Op X) (x y : X × Y) :
    leftOp X Y M x y = M x.1 y.1 * (1:Op Y) x.2 y.2 := rfl

variable {k : ℕ} {W : Fin k → Type}
  [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

def cell (U : Op (X × Y)) (A : ∀ j,Op (W j)) : Op (Space X Y W) :=
  Matrix.of fun x y => U x.1 y.1 * ∏ j,A j (x.2 j) (y.2 j)

omit [DecidableEq X] [DecidableEq Y] [(i : Fin k) → DecidableEq (W i)] in
theorem cell_mul (U V : Op (X × Y)) (A B : ∀ j,Op (W j)) :
    cell U A * cell V B = cell (U*V) (fun j => A j * B j) := by
  ext x y
  simp only [cell,of_apply,Matrix.mul_apply,Fintype.sum_prod_type (α₁ := X × Y) (α₂ := Layer W)]
  rw [Fintype.prod_sum (fun (i : Fin k) (j : W i) => A i (x.2 i) j * B i j (y.2 i)),
    Finset.sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ =>
    by rw [prod_mul_distrib];ring

omit [DecidableEq X] [DecidableEq Y] [(i : Fin k) → DecidableEq (W i)] in
theorem cell_avg [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)]
    (U : Op (X × Y)) (A : ∀ j,Op (W j)) :
    trace (cell U A) = Fintype.card (Space X Y W) * (avg U * ∏ j,avg (A j)) := by
  have hc : (Fintype.card (Space X Y W):ℂ) =
      (Fintype.card (X × Y):ℂ) * ∏ j,(Fintype.card (W j):ℂ) := by
    rw [Fintype.card_prod,Fintype.card_pi,Nat.cast_mul,Nat.cast_prod]
  have he : trace (cell U A) = trace U * ∏ j, trace (A j) := by
    simp only [trace,Matrix.diag_apply,cell,of_apply,Fintype.sum_prod_type (α₁ := X × Y) (α₂ := Layer W)]
    rw [Fintype.prod_sum (fun (i : Fin k) (j : W i) => A i j j),Finset.sum_mul_sum]
  rw [he,hc,mul_mul_mul_comm,← Finset.prod_mul_distrib]
  have hh {J : Type} [Fintype J] [Nonempty J] (M : Op J) :
      (Fintype.card J:ℂ) * avg M = trace M := mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_pos.ne')
  simp only [hh]

theorem cell_left (U : Op (X × Y)) :
    cell U (fun _ => 1 : ∀ j,Op (W j)) = leftOp _ _ U := by
  ext x y
  rw [cell,of_apply,left_entry]
  by_cases he : x.2 = y.2
  · rw [he];simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [one_apply_ne he];congr 1;exact prod_eq_zero (mem_univ i) (one_apply_ne hi)

def swivel (X Y : Type) (W : Fin k → Type) (σ : Perm I) (x : I → Space X Y W) (i : I) :
    Space X Y W := (( (x i).1.1,(x (σ i)).1.2 ),(x i).2)

def twist (X Y : Type) (W : Fin k → Type) (σ : Perm I) : Perm (I → Space X Y W) where
  toFun := swivel X Y W σ
  invFun := swivel X Y W σ.symm
  left_inv x := by funext i;simp [swivel]
  right_inv x := by funext i;simp [swivel]

theorem tensor_twist (σ : Perm I) (L : I → Op X) (R : I → Op Y) (M : ∀ _ : I,∀ j,Op (W j)) :
    renameOp (twist X Y W σ) (tensor (fun i => JointAreaLaws.word (L i) (R i) (M i))) =
    tensor (fun i => cell (matKron (L i) (R (σ.symm i))) (M i)) := by
  ext x y
  change tensor _ (swivel X Y W σ x) (swivel X Y W σ y) = _
  simp only [tensor_entry,JointAreaLaws.word,swivel,of_apply,cell,matKron,Finset.prod_mul_distrib]
  rw [← Equiv.prod_comp σ (fun i => R (σ.symm i) (x i).1.2 (y i).1.2)]
  simp

theorem single_map (i : I) (M : Op X) : oneFactor i M = onFactor (funSplitAt i X) M :=
  Decode.factor_ident _ _

theorem copies_herm (A : Op X) (ha : A.IsHermitian) :
    (∑ i : I,oneFactor i A).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by rw [single_map];exact (embed_hermitian _ ha).eq


end JointAreaLaws.Replica
