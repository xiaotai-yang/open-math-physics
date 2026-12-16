import Gibbs.Insertion.Evolution

/-! # Decomposing the interaction into an open restriction and its remainder -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



def keep (D : Interaction d) (S : Region d) : Interaction d :=
  fun Z => if Z ⊆ S then D Z else 0

def omitOn (D : Interaction d) (S : Region d) : Interaction d :=
  fun Z => if Z ⊆ S then 0 else D Z

lemma cut_add (D : Interaction d) (S : Region d) : keep D S + omitOn D S = D := by
  funext Z
  simp only [Pi.add_apply,keep,omitOn]
  split <;> simp

lemma cut_support (D : Interaction d) (S : Region d) (Z : Region d) :
    (keep D S Z = D Z ∨ keep D S Z = 0) ∧
      (omitOn D S Z = D Z ∨ omitOn D S Z = 0) := by
  unfold keep omitOn
  split <;> simp

lemma cut_bounds (r : RangeOn Λ D R) (i : Incident Λ D J)
    (e : ∀ Z, V Z = D Z ∨ V Z = 0) : RangeOn Λ V R ∧ Incident Λ V J := by
  constructor
  · intro Z z v
    apply r Z z
    rw [←(e Z).resolve_right v]
    exact v
  intro x h
  apply le_trans _ (i x h)
  apply sum_le_sum
  intro Z _
  rcases e Z with k|k
  · rw [k]
  · rw [k,norm_zero]
    split <;> simp

lemma keep_self (i : HermitianOn Λ D) (S : Region d) : HermitianOn Λ (keep D S) := by
  intro Z z
  unfold keep
  split
  · exact i Z z
  · exact isHermitian_zero

lemma keep_total (j : S ⊆ Λ) (D : Interaction d) :
    total Λ (keep D S) = localOp j (total S D) := by
  rw [total_restrict]
  have y : supports S = (supports Λ).filter (fun Z => Z ⊆ S) := by
    ext Z
    rw [mem_filter,mem_supports,mem_supports]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a,b.trans j⟩,b⟩,fun ⟨a,b⟩ => ⟨a.1,b⟩⟩
  rw [y,sum_filter,total]
  apply sum_congr rfl
  intro Z z
  have v := (mem_supports.mp z).2
  rw [term_eq v,term_eq v,keep]
  split <;> simp

end Gibbs.Insertion

