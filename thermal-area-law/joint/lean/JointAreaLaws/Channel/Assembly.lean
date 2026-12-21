import JointAreaLaws.Channel.Reconnect
import JointAreaLaws.Channel.Packet

/-! Exact contraction to the spatial tensor network. The enormous time-history spaces do not appear in the resulting entries. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Kernel
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {n : ℕ}

def assemble (p : Perm I) (P : I → J → Op X) (Q : I → J → J → Op (Z × Y)) :=
  ∑ f : I → J, joint (tensor (fun i => P i (f i)))
    (pairGates p (fun i => Q i (f i) (f (p i))))

def bridges (p : Perm I) (B : I → Op (Z × Y)) (P : I → Packet n J X Y Z)
    (i : I) (a b : J) :=
  bridge (B i) ((P i).last a) ((P (p i)).first b)

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem fibers_sum {K : Type} [Fintype K] (x y : I → X) (P : K → Op (I → X × Y)) :
    fibers x y (∑ i,P i) = ∑ i,fibers x y (P i) := map_sum _ _ _

theorem assemble_entry (p : Perm I) (P : I → J → Op X) (Q : I → J → J → Op (Z × Y))
    (x y : I → X × Y × Z) :
    assemble p P Q x y =
      ∑ f : I → J,∏ i, P i (f i) (x i).1 (y i).1 *
        Q i (f i) (f (p i)) ((x i).2.2,(x (p i)).2.1) ((y i).2.2,(y (p i)).2.1) := by
  rw [assemble,Matrix.sum_apply]
  refine sum_congr rfl fun f _ => ?_
  rw [joint_entry,tensor_entry,prod_mul_distrib];rfl

theorem assemble_eq (p : Perm I) (B : I → Op (Z × Y)) {P : I → Packet n J X Y Z}
    {F : I → Op (Fin n → X × Y × Z)} (h : ∀ i,Shows (P i) (F i)) :
    connect (buffer X (pairGates p B)) n F = assemble p (fun i => (P i).core) (bridges p B P) := by
  suffices ∀ x y : I → X, fibers x y (connect (buffer X (pairGates p B)) n F) =
      fibers x y (assemble p (fun i => (P i).core) (bridges p B P)) by
    ext a b
    exact congrFun (congrFun (this (Prod.fst ∘ a) (Prod.fst ∘ b)) (Prod.snd ∘ a)) (Prod.snd ∘ b)
  intro x y
  rw [separate,assemble,fibers_sum]
  simp only [h _ _ _]
  let g i j := (P i).core j (x i) (y i) • joint ((P i).first j) ((P i).last j)
  rw [MultilinearMap.map_sum _ (α := fun _ => J) g]
  refine sum_congr rfl fun f _ => ?_
  unfold g
  rw [MultilinearMap.map_smul_univ _ (fun i => (P i).core (f i) (x i) (y i))
    (fun i => joint ((P i).first (f i)) ((P i).last (f i))),
    reconnect p B (fun i => (P i).first (f i)) (fun i => (P i).last (f i)),fibers_joint,
    tensor_entry]
  rfl

theorem assemble_branch [DecidableEq J] (p : Perm I) (B : I → Op (Z × Y))
    {P : I → Packet n J X Y Z} {F : I → Op (Fin n → X × Y × Z)} (h : ∀ i,Shows (P i) (F i))
    (s : Finset I) (j : J) :
    let Ps := s.piecewise (fun _ => absent n J X Y Z j) P
    branch (buffer X (pairGates p B)) F s =
      assemble p (fun i => (Ps i).core) (bridges p B Ps) := by
  apply assemble_eq
  intro i
  by_cases hi : i ∈ s
  · simpa only [piecewise_eq_of_mem _ _ _ hi] using
      (shows_absent (n := n) (X := X) (Y := Y) (Z := Z) j)
  simpa only [piecewise_eq_of_notMem _ _ _ hi] using h i


end JointAreaLaws.Channel
