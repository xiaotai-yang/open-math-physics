import JointAreaLaws.Links.Margin

/-! Intermediate Hamiltonians in which a subset of the virtual edges
has been realized using local spin paths. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Equiv
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 800000

structure Network (I X : Type) [Fintype X] [DecidableEq X] where
  n : I → ℕ
  F : I → Ends X
  w : I → ℝ
  base : Op X

namespace Network
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  (L : Network I X) (t : ℝ) {s : Finset I} {i j : I}

abbrev path (i : I) := PathBits (L.n i)
abbrev paths (s : Finset I) := Parts L.path s
abbrev line (i : I) := Spins.chain (L.n i)
abbrev ends (s : Finset I) (i : I) := (L.F i).lift (leftOp X (L.paths s))

def virtual := L.base + ∑ i,(t:ℂ) • (L.F i).target (L.w i)

def live (hi : i ∈ s) :=
  (1:Op X) ⊗ₖ coordinate L.path hi (L.line i).D.H.mat +
    ((Line.coupling (L.n i) (L.w i):ℂ) •
      ((L.F i).A.op ⊗ₖ coordinate L.path hi (L.line i).inlet) +
    ((L.line i).strength (L.w i):ℂ) •
      ((L.F i).B.op ⊗ₖ coordinate L.path hi (L.line i).outlet))

def switch (s : Finset I) (i : I) : Op (X × L.paths s) :=
  (t:ℂ) • if h : i ∈ s then L.live h else (L.ends s i).target (L.w i)

def matrix (s : Finset I) : Op (X × L.paths s) :=
  leftOp _ _ L.base + ∑ i,L.switch t s i

def remainder (s : Finset I) (i : I) : Op (X × L.paths s) :=
  leftOp _ _ L.base + ∑ j ∈ univ.erase i,L.switch t s j

theorem start : L.matrix t ∅ = leftOp X (L.paths ∅) (L.virtual t) := by
  simp only [matrix,switch,dif_neg (notMem_empty _),virtual,map_add,map_sum,map_smul,
    ends,Ends.target_lift]

theorem separate (s : Finset I) (i : I) :
    L.matrix t s = L.remainder t s i + L.switch t s i := by
  rw [matrix,remainder,add_assoc,sum_erase_add _ _ (mem_univ _)]

theorem inactive (hi : i ∉ s) :
    L.matrix t s = L.remainder t s i + (t:ℂ) • (L.ends s i).target (L.w i) := by
  rw [L.separate t s i,switch,dif_neg hi]

omit [Fintype I] in
theorem other_live (hi : i ∉ s) (hj : j ∈ s) :
    renameOp (peel L.path X hi) (L.live (mem_insert_of_mem hj)) =
      leftOp _ _ (L.live hj) := by
  rw [live,map_add,map_add,map_smul,map_smul,peel_old L.path hi hj,peel_old L.path hi hj,peel_old L.path hi hj,
    live,map_add,map_add,map_smul,map_smul]
  rfl

omit [Fintype I] in
theorem new_live (hi : i ∉ s) :
    renameOp (peel L.path X hi) (L.live (mem_insert_self _ _)) =
      (L.ends s i).wire (L.line i) (L.w i) := by
  rw [live,map_add,map_add,map_smul,map_smul,peel_new L.path hi,peel_new L.path hi,peel_new L.path hi,
    one_kronecker_one,Ends.wire_eq]
  rfl

omit [Fintype I] in
theorem other_switch (hi : i ∉ s) (hij : j ≠ i) :
    renameOp (peel L.path X hi) (L.switch t (insert i s) j) =
      leftOp _ _ (L.switch t s j) := by
  by_cases hj : j ∈ s
  · rw [switch,switch,dif_pos (mem_insert_of_mem hj),dif_pos hj,map_smul,map_smul,L.other_live]
  have hn : j ∉ insert i s := fun e => hj ((mem_insert.mp e).resolve_left hij)
  rw [switch,switch,dif_neg hn,dif_neg hj,map_smul,map_smul,ends,ends,Ends.target_lift,
    Ends.target_lift,peel_first L.path hi]

theorem installed (hi : i ∉ s) :
    renameOp (peel L.path X hi) (L.matrix t (insert i s)) =
      L.remainder t s i ⊗ₖ (1:Op (L.path i)) + (t:ℂ) • (L.ends s i).wire (L.line i) (L.w i) := by
  rw [L.separate t _ i,map_add,switch,dif_pos (mem_insert_self _ _),map_smul,L.new_live]
  congr 1
  change _ = leftOp _ _ (L.remainder t s i)
  rw [remainder,map_add,map_sum,peel_first L.path hi,remainder,map_add,map_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => L.other_switch t hi (mem_erase.mp hj).1)

theorem finish :
    L.matrix t univ = leftOp _ _ L.base + ∑ i,(t:ℂ) • L.live (mem_univ i) := by
  simp only [matrix,switch,mem_univ,dif_pos]

end Network
end JointAreaLaws.Wire
