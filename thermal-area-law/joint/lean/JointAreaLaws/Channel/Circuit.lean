import JointAreaLaws.Channel.Separate

/-! Local channel reduction is an exact identity in the presence of arbitrary surrounding histories. -/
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

theorem tensor_unit {J T : Type} [Fintype J] [DecidableEq T] (x y : J → T) :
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

omit [Fintype X] [Fintype Y] in
theorem pure_unit (x y : Fin n → X × Y) :
    Matrix.single x y (1:ℂ) = pure (fun i => Matrix.single (x i).1 (y i).1 1)
      (fun i => Matrix.single (x i).2 (y i).2 1) := by
  rw [← tensor_unit,pure]
  congr 1;funext i
  change _ = Matrix.single _ _ (1:ℂ) ⊗ₖ Matrix.single _ _ 1
  rw [Matrix.single_kronecker_single,one_mul]

theorem pure_test {T : Type} [AddCommGroup T] [Module ℂ T]
    (L R : MultilinearMap ℂ (fun _ : I => Op (Fin n → X × Y)) T)
    (h : ∀ (C : I → Fin n → Op X) (W : I → Fin n → Op Y),
      L (fun i => pure (C i) (W i)) = R (fun i => pure (C i) (W i))) (F) :
    L F = R F := by
  have he : F = fun i => ∑ a,∑ b, F i a b • Matrix.single a b (1:ℂ) := by
    funext i;simp only [Matrix.smul_single,smul_eq_mul,mul_one,← matrix_eq_sum_single]
  rw [he]
  let g i a := ∑ b,F i a b • Matrix.single a b (1:ℂ)
  rw [L.map_sum (α := fun _ => Fin n → X × Y) g,R.map_sum (α := fun _ => Fin n → X × Y) g]
  refine sum_congr rfl fun a _ => ?_
  let k i b := F i (a i) b • Matrix.single (a i) b (1:ℂ)
  unfold g
  rw [L.map_sum (α := fun _ => Fin n → X × Y) k,R.map_sum (α := fun _ => Fin n → X × Y) k]
  refine sum_congr rfl fun b _ => ?_
  unfold k
  rw [L.map_smul_univ (fun i => F i (a i) (b i)) (fun i => Matrix.single (a i) (b i) 1),
    R.map_smul_univ (fun i => F i (a i) (b i)) (fun i => Matrix.single (a i) (b i) 1)]
  simp only [pure_unit]
  exact congrArg _ (h _ _)

theorem separate (B : Op (I → Y)) (x y : I → X) (F : I → Op (Fin n → X × Y)) :
    fibers x y (connect (buffer X B) n F) =
      connect B n (fun i => output n (x i) (y i) (F i)) :=
  pure_test ((fibers x y).compMultilinearMap (connect (buffer X B) n))
    ((connect B n).compLinearMap (fun i => output n (x i) (y i))) (pure_connect B x y) F


end JointAreaLaws.Channel
