import Gibbs.Gauge.Retention
import Gibbs.Geometry.Assembly
import Gibbs.Sheet.Diagonal

/-! # A uniformly bounded diagonal interaction with specified supports -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {b : Bans d} {w : ℕ} {K : ℝ}

def penalty (W : Box d) (I : Finset (Fin d)) (K : ℝ) (x : Site d) : Op (Bits (cell x)) :=
  diagonal fun s => ((if flux W I s x ≠ 0 then K else 0 : ℝ) : ℂ)

def table (b : Bans d) (z : Site d) (w : ℕ) (I : Finset (Fin d)) (K : ℝ) : Interaction d :=
  Assembly.make (fun i : carrier b z w => cell i)
    (fun i => penalty (box b z w) I K i)

def bound (d : ℕ) (K : ℝ) := ((3^d : ℕ) : ℝ) * K

lemma penalty_bound (e : 0 ≤ K) (x : Site d) :
    ‖penalty W I K x‖ ≤ K := by
  apply norm_diagonal_bound e
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · rw [abs_of_nonneg e]
  · rw [abs_zero];exact e

lemma hermitian : HermitianOn Λ (table b z w I K) :=
  Assembly.hermitian _ _ (fun _ => real_diagonal _) _

lemma bounded : RangeOn Λ (table b z w I K) 2 :=
  Assembly.finite_range _ _ (fun _ => cell_small _) _

lemma incident (h : 0 ≤ K) : Incident Λ (table b z w I K) (bound d K) :=
  Assembly.incident _ _ h (fun _ => penalty_bound h _) (count _) _

lemma one_diag (x : Site d) (X : Region d) :
    ∃ f, Assembly.single (cell x) (penalty W I K x) X = diagonal f := by
  by_cases e : X = cell x
  · subst X
    rw [Assembly.at_support,penalty]
    exact ⟨_,rfl⟩
  · rw [Assembly.away e]
    exact ⟨fun _ => 0,diagonal_zero.symm⟩

lemma diagonal_form (X : Region d) :
    ∃ f, (table b z w I K X) = diagonal f := by
  have t := fun i : carrier b z w => one_diag (W := box b z w) (I := I) (K := K) i.val X
  choose f g using t
  rw [table,Assembly.make,Finset.sum_apply]
  simp_rw [g]
  exact ⟨_,sum_diagonal _ _⟩

lemma term_diag (i : X ⊆ Λ) :
    ∃ f, term Λ (table b z w I K) X = diagonal f := by
  obtain ⟨f,h⟩ := diagonal_form (b := b) (z := z) (w := w) (I := I) (K := K) X
  rw [term_eq i,h,localOp_diagonal]
  exact ⟨_,rfl⟩

theorem base (q : IsCube Λ) (p : 0 ≤ K) : Marked.Base Λ (table b z w I K) 2 (bound d K) := by
  refine ⟨q,hermitian,by decide,mul_nonneg (Nat.cast_nonneg _) p,bounded,incident p,?_⟩
  intro X i Y j
  obtain ⟨_,x⟩ := term_diag (b := b) (z := z) (w := w) (I := I) (K := K) (mem_supports.mp i).2
  obtain ⟨_,y⟩ := term_diag (b := b) (z := z) (w := w) (I := I) (K := K) (mem_supports.mp j).2
  rw [x,y,Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext; exact mul_comm _ _


end Gibbs.Gauge

