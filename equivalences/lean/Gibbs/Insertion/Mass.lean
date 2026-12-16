import Gibbs.Insertion.OneTerm

/-! # Counting only interaction terms which can reach the tested support -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


def mass (Λ : Region d) (V : Interaction d) (I : Region d) :=
  ∑ Z ∈ supports Λ, if Disjoint Z I then 0 else ‖V Z‖

lemma mass_eq (Λ : Region d) (V : Interaction d) (I : Region d) :
    mass Λ V I = ∑ Z ∈ touching Λ I, ‖V Z‖ := by
  simp only [mass,touching,sum_filter,ite_not]

lemma mass_le (i : Incident Λ V J) (p : X ⊆ Λ) :
    mass Λ V X ≤ J*X.card := by
  rw [mass_eq]
  exact i.budget p _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

lemma mass_union (Λ X Y : Region d) (V : Interaction d) (r : ℕ) :
    mass Λ V (hood Λ (X ∪ Y) r) ≤ mass Λ V (hood Λ X r)+mass Λ V (hood Λ Y r) := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro Z _
  split
  · split_ifs <;> positivity
  next h =>
    obtain ⟨x,t,v⟩ := not_disjoint_iff.mp h
    obtain ⟨l,y,u,k⟩ := mem_hood.mp v
    rcases mem_union.mp u with a|b
    · rw [if_neg (not_disjoint_iff.mpr ⟨x,t,mem_hood.mpr ⟨l,y,a,k⟩⟩)]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [if_neg (not_disjoint_iff.mpr ⟨x,t,mem_hood.mpr ⟨l,y,b,k⟩⟩)]
      exact le_add_of_nonneg_left (by split <;> positivity)

lemma mass_near (v : RangeOn Λ V R) (i : Incident (hood Λ X h) V ε)
    (t : r+R ≤ h) :
    mass Λ V (hood Λ X r) ≤ ε*(hood Λ X r).card := by
  rw [mass_eq]
  let U := (touching Λ (hood Λ X r)).filter fun Z => V Z ≠ 0
  have u : U ⊆ supports (hood Λ X h) := by
    intro Z hZ
    obtain ⟨g,n⟩ := mem_filter.mp hZ
    obtain ⟨z,a⟩ := mem_filter.mp g
    obtain ⟨l,p⟩ := mem_supports.mp z
    exact mem_supports.mpr ⟨l,(touch_growth p (v Z z n) a).trans (hood_mono t)⟩
  refine le_trans ?_ (i.budget (hood_mono (by omega : r ≤ h)) U u
    (fun _ g => (mem_filter.mp (mem_filter.mp g).1).2))
  unfold U
  simp only [sum_filter]
  apply sum_le_sum
  intro Z _
  by_cases b : V Z = 0 <;> simp [b]

end Gibbs.Insertion

