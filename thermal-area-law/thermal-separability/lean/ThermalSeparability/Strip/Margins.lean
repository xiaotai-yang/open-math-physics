import ThermalSeparability.Powers.Budget
import JointAreaLaws.LocalTerms

/-! The union of the R levels beyond each cut pays for all terms
that cross any selected cut. Only the strictly intermediate levels
are charged. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

def front (i : ℕ) := univ.filter fun x => P.level x ≤ i

@[simp] theorem mem_front {x : Λ.Point} {i : ℕ} : x ∈ P.front i ↔ P.level x ≤ i := by
  simp [front]

theorem front_mono : Monotone P.front := fun _ _ e _ h => (P.mem_front).mpr ((P.mem_front.mp h).trans e)

theorem front_start (i : ℕ) : A ⊆ P.front i := by
  intro x hx
  rw [P.mem_front,P.start _ hx]
  exact Nat.zero_le _

theorem end_outside {i : ℕ} (hi : i ≤ l) : C ⊆ (P.front i)ᶜ := by
  intro x hx
  rw [mem_compl,P.mem_front]
  exact not_le.mpr (hi.trans_lt (P.stop x hx))

def margin (i R : ℕ) := P.front (i+R) \ P.front i

theorem margin_card {i : ℕ} (h : i+R ≤ l) : (P.margin i R).card ≤ R*p := by
  let f (j : ℕ) := univ.filter fun x => P.level x = j
  have sub : P.margin i R ⊆ (Ioc i (i+R)).biUnion f := by
    intro x hx
    simp only [margin,mem_sdiff,mem_front,not_le] at hx
    exact mem_biUnion.mpr ⟨P.level x,mem_Ioc.mpr ⟨hx.2,hx.1⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ Ioc i (i+R), p := by
      refine sum_le_sum fun j hj => P.width j (by obtain ⟨_,_⟩ := mem_Ioc.mp hj;omega)
        ((mem_Ioc.mp hj).2.trans h)
    _ = _ := by simp

def margins (R : ℕ) (I : List ℕ) := I.toFinset.biUnion fun i => P.margin i R

theorem margins_card {I : List ℕ} (h : ∀ i ∈ I, i+R ≤ l) :
    (P.margins R I).card ≤ I.length * (R*p) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ I.toFinset, R*p :=
      sum_le_sum fun i hi => P.margin_card (h i (List.mem_toFinset.mp hi))
    _ = I.toFinset.card * (R*p) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le I)

theorem range_split (hz : Λ.InRange Z R) (i : ℕ) :
    Z ⊆ (P.front i)ᶜ ∨ Z ⊆ P.front (i+R) := by
  by_cases h : Z ⊆ (P.front i)ᶜ
  · exact Or.inl h
  obtain ⟨x,hx,e⟩ := not_subset.mp h
  simp only [mem_compl,not_not,mem_front] at e
  exact Or.inr fun y hy => P.mem_front.mpr ((P.lip y x).trans
    (Nat.add_le_add e (hz y hy x hx)))

theorem range_inside (hz : Λ.InRange Z R) {I : List ℕ} {i : ℕ} (hi : i ∈ I)
    (h : Disjoint Z (P.margins R I)) :
    Z ⊆ (P.front i)ᶜ ∨ Z ⊆ P.front i := by
  apply (P.range_split hz i).imp_right
  intro g x hx
  by_contra e
  exact disjoint_left.mp h hx (mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,
    mem_sdiff.mpr ⟨g hx,e⟩⟩)

theorem selector_product (S : Λ.Region) (a c : Λ.Basis Z) :
    Λ.lift Z (Matrix.single a c 1) = joined S (selector a c S) (selector a c Sᶜ) := by
  ext x y
  rw [lift_unit,joined_eq]
  have e : (∀ i, compatible a c i (x i) (y i)) ↔
      (∀ i : ↥S, compatible a c i.val (x i.val) (y i.val)) ∧
      (∀ i : ↥(Sᶜ), compatible a c i.val (x i.val) (y i.val)) := by
    refine ⟨fun h => ⟨fun _ => h _,fun _ => h _⟩,?_⟩
    rintro ⟨h,g⟩ i
    by_cases hi : i ∈ S
    · exact h ⟨i,hi⟩
    · exact g ⟨i,mem_compl.mpr hi⟩
  classical
  simp only [submatrix_apply,matKron,selector,of_apply]
  split_ifs with h g k j <;> first | rfl | simp_all only [mul_one,mul_zero] <;> tauto

end ThermalSeparability.Strip
