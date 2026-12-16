import Gibbs.Marked.Reference

/-! # Connected neighborhoods for a perturbation of any fixed range -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

structure Boxes (Λ : Region d) (V : Interaction d) (k b : ℕ)
    (box : Region d → Region d) : Prop where
  cube : ∀ X ∈ Active Λ V, IsCube (box X)
  inside : ∀ X ∈ Active Λ V, box X ⊆ Λ
  margin : ∀ X ∈ Active Λ V, hood Λ X k ⊆ box X
  bound : ∀ X ∈ Active Λ V, (box X).card ≤ b

def volume (d k r : ℕ) := (2*(r+k)+1)^d

theorem boxes (c : IsCube Λ) (k : ℕ) (v : RangeOn Λ V r) :
    ∃ box, Boxes Λ V k (volume d k r) box := by
  have g (X) (i : X ∈ Active Λ V) :=
    c.cover (s := k) (mem_supports.mp (mem_filter.mp i).1).1
      (v X (mem_filter.mp i).1 (mem_filter.mp i).2)
  choose! box n l j m using g
  exact ⟨box,n,l,j,m⟩

lemma Boxes.contain (g : Boxes Λ V k b box) (i : X ∈ Active Λ V) : X ⊆ box X :=
  (sub_hood (mem_supports.mp (active_sub i)).2).trans (g.margin X i)

lemma Boxes.cost (g : Boxes Λ V k b box) (a : Base Λ D k J) (i : X ∈ Active Λ V)
    (p : |t| ≤ 1) :
    ‖move (total Λ D) t (term Λ V X)‖ ≤ Real.exp (2*(J*b)) * ‖V X‖ := by
  have u := (mem_supports.mp (active_sub i)).2
  have v : ‖core Λ D (box X)‖ ≤ J * b :=
    (a.core_cost (g.inside X i)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g.bound X i)) a.nonneg)
  rw [term_eq u,a.drop u (Supported.of_local _ _) (g.margin X i)]
  exact (move_cost p v _).trans
    (mul_le_mul_of_nonneg_left (localOp_norm _ _) (Real.exp_pos _).le)

def applied (Λ : Region d) (V : Interaction d) (box : Region d → Region d) :=
  batch Λ V (Active Λ V) box

def function (Λ : Region d) (D V : Interaction d) (box : Region d → Region d)
    (U : Region d) := relative (total Λ D) (applied Λ V box U)

lemma Boxes.local_change (g : Boxes Λ V k b box) (a : Base Λ D k J) (U : Region d) :
    function Λ D V box U = relative (core Λ D U) (applied Λ V box U) := by
  rw [function,whole Λ D U]
  apply rel_drop (a.inside _)
  refine Commute.sum_left _ _ _ fun X j => ?_
  obtain ⟨i,l⟩ := mem_filter.mp j
  have s := (mem_supports.mp (active_sub i)).2
  rw [term_eq s]
  exact a.outside s (Supported.of_local _ _) ((g.margin _ i).trans l)


end Gibbs.Marked
