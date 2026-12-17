import Gibbs.Geometry.Assembly
import Gibbs.CKG.Speed

/-!
# Finite-range exchange graphs
The direction is a bookkeeping choice. Axial bonds always point in
the positive coordinate direction. Each bond has one label.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

abbrev Edge (d : ℕ) := Site d × Site d
variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

def ends (e : Edge d) : Region d := {e.1,e.2}

lemma left_in (e : Edge d) : e.1 ∈ ends e := by simp [ends]
lemma right_in (e : Edge d) : e.2 ∈ ends e := by simp [ends]
lemma ends_nonempty (e : Edge d) : (ends e).Nonempty := ⟨_,left_in e⟩
lemma mem_ends : x ∈ ends e ↔ x = e.1 ∨ x = e.2 := by simp [ends]

def Internal (Λ : Region d) (E : Finset (Edge d)) := ∀ e ∈ E, ends e ⊆ Λ
def Short (R : ℕ) (E : Finset (Edge d)) := ∀ e ∈ E, Near R e.1 e.2

lemma Short.small (q : Short R E) (e : E) : Small (ends e.val) R := by
  intro i h j k
  have g := q e e.property
  rcases mem_ends.mp h with rfl|rfl <;> rcases mem_ends.mp k with rfl|rfl
  · apply near_self
  · exact g
  · exact g.symm
  · apply near_self

lemma Short.degree (q : Short R E) (x : Site d) :
    (univ.filter (fun e : E => x ∈ ends e.val)).card ≤ ((2*R+1)^d)^2 := by
  have i : (univ.filter (fun e : E => x ∈ ends e.val)).image Subtype.val ⊆
      ball x R ×ˢ ball x R := by
    intro j h
    obtain ⟨e,m,rfl⟩ := mem_image.mp h
    have p := q e e.property
    apply mem_product.mpr
    simp only [mem_ball]
    rcases mem_ends.mp (mem_filter.mp m).2 with rfl|rfl
    · exact ⟨near_self _ _,p⟩
    · exact ⟨p.symm,near_self _ _⟩
  have b := card_le_card i
  rwa [card_image_of_injective _ Subtype.val_injective,card_product,ball_card,← sq] at b

def step (x : Site d) (i : Fin d) : Site d := fun j => x j + if i = j then 1 else 0

lemma step_ne (x : Site d) (i : Fin d) : x ≠ step x i := by
  intro h
  have b := congrFun h i
  simp [step] at b

lemma step_near (x : Site d) (i : Fin d) : Near 1 x (step x i) := by
  intro j
  unfold step; split <;> omega

def axial (Λ : Region d) : Finset (Edge d) :=
  (Λ ×ˢ Λ).filter (fun e => ∃ i, e.2 = step e.1 i)

lemma mem_axial : e ∈ axial Λ ↔ (e.1 ∈ Λ ∧ e.2 ∈ Λ) ∧ ∃ i, e.2 = step e.1 i := by
  simp only [axial,mem_filter,mem_product]

lemma axial_internal (Λ : Region d) : Internal Λ (axial Λ) := by
  intro e m x h
  have p := (mem_axial.mp m).1
  rcases mem_ends.mp h with rfl|rfl
  · exact p.1
  · exact p.2

lemma axial_short (Λ : Region d) : Short 1 (axial Λ) := by
  intro e m
  obtain ⟨i,h⟩ := (mem_axial.mp m).2
  rw [h]
  exact step_near _ _

lemma axial_ne (m : e ∈ axial Λ) : e.1 ≠ e.2 := by
  obtain ⟨i,h⟩ := (mem_axial.mp m).2
  rw [h]
  exact step_ne _ _

lemma axial_mono {I : Region d} (p : I ⊆ Λ) : axial I ⊆ axial Λ := by
  intro e h
  obtain ⟨⟨a,b⟩,c⟩ := mem_axial.mp h
  exact mem_axial.mpr ⟨⟨p a,p b⟩,c⟩

end Magnets
