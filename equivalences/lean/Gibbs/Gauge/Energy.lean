import Gibbs.Gauge.Table
import Gibbs.Bicolor.SumRule

/-! # The open-box Hamiltonian counts precisely the retained violations -/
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

lemma each (u : cube y a ⊆ cube z w) (i : x ∈ carrier b z w) :
    total (cube y a) (Assembly.single (cell x) (penalty (box b z w) I K x)) =
      diagonal fun s => if x ∈ (code (box b y a) I (cube y a)).read s then (K:ℂ) else 0 := by
  by_cases j : cell x ⊆ cube y a
  · rw [Assembly.inside j ⟨x,center x⟩,penalty,localOp_diagonal]
    congr 1
    funext s
    rw [cell_measure]
    simp [← retained u i,j,apply_ite Complex.ofReal]
  · rw [Assembly.outside j]
    symm
    refine Eq.trans ?_ diagonal_zero
    congr 1
    funext s
    exact if_neg fun h => j ((retained u i _).mpr h).1

theorem energy (u : cube y a ⊆ cube z w) :
    total (cube y a) (table b z w I K) =
      diagonal fun s => ((K*((code (box b y a) I _).read s).card : ℝ) : ℂ) := by
  rw [table,Assembly.decompose]
  have l := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i (_ : i ∈ (univ : Finset (carrier b z w))) => each (K := K) (I := I) u i.property)
  rw [l,sum_diagonal]
  congr 1
  funext s
  let F := (code (box b y a) I _).read s
  have v : ∑ i : carrier b z w, (if i.val ∈ F then (K:ℂ) else 0) =
      ∑ i ∈ carrier b z w, if i ∈ F then (K:ℂ) else 0 :=
    (sum_subtype (carrier b z w) (fun _ => Iff.rfl)
      (fun i => if i ∈ F then (K:ℂ) else 0)).symm
  have t : (carrier b z w).filter (· ∈ F) = F := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun j => members (I := I) (b := b) u s j))
  rw [v,← sum_filter,t,sum_const,nsmul_eq_mul,mul_comm,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem priced (u : cube y a ⊆ cube z w) :
    Bicolor.coded (code (box b y a) I (cube y a)) (total (cube y a) (table b z w I K))
      (Real.exp (-K)) := Bicolor.cost_coded (energy u)


end Gibbs.Gauge
