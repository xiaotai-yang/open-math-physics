import Gibbs.Insertion.Exchange

/-! # Moving a local operator between the two ends of the Gibbs factor -/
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



def Ends (F : Op (Bits Λ) →L[ℂ] ℂ) (H : Op (Bits Λ)) (n : ℕ) (a : ℝ) :=
  0 ≤ a ∧ ∀ X : Region d, X ⊆ Λ → ∀ A : Op (Bits Λ), Supported X A →
    ‖F (halfGibbs H*A)‖ ≤ a*exp (size Λ X (n^4))*‖A‖ ∧
    ‖F (A*halfGibbs H)‖ ≤ a*exp (size Λ X (n^4))*‖A‖

def Insertions (H : Op (Bits Λ)) (n : ℕ) : Prop :=
  ∀ (F : Op (Bits Λ) →L[ℂ] ℂ) (a : ℝ), Ends F H n a →
    ∀ x ∈ band, Bound ((start F H).comp (run H x)) (n^4) (4*a) 2

theorem Control.insertions (g : Control H n R J ε ρ)
    (v : Adequate d n R J ε ρ M β) : Insertions H n := by
  intro F a o x h
  apply g.insert v o.1 _ _ h
  · intro X i A k
    rw [start_apply,one_mul]
    exact (o.2 X i A k).1
  · intro X i A k
    rw [ContinuousLinearMap.comp_apply,start_end,one_mul]
    exact (o.2 X i A k).2

open Filter in
theorem single_insertion (d R : ℕ) (j : 0 ≤ J) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (Λ : Region d) (D V : Interaction d),
      HermitianOn Λ D → RangeOn Λ D R → Incident Λ D J → RangeOn Λ V R →
      Incident Λ V (radius J n) → Insertions (total Λ D+total Λ V) n := by
  filter_upwards [ready d R j] with n q
  obtain ⟨x,y,l,ρ,w,v⟩ := q
  exact fun _ _ _ h r i b e => (at_scale h r i j b e x y l w).insertions v

end Gibbs.Insertion

