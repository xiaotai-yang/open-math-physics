import Magnets.Width.Components

/-! # Ordering sites by a possibly noninjective key -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

namespace Grid
variable {α β : Type} [DecidableEq α] {A : Finset α}

lemma ordered [LinearOrder β] (f : α → β) (P : Finset α → Prop)
    (h : ∀ U ⊆ A, ∀ p ∈ A, (∀ x ∈ U, f x ≤ f p) → (∀ y ∈ A, y ∉ U → f p ≤ f y) → P U) :
    Scan P A := by
  suffices k : ∀ I : Finset α, I ⊆ A → (∀ x ∈ I, ∀ y ∈ A, y ∉ I → f x ≤ f y) →
      Scan P I from k A (Subset.refl _) fun _ _ _ u q => (q u).elim
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro i a
    rcases I.eq_empty_or_nonempty with rfl|v
    · exact .start
    obtain ⟨p,r,e⟩ := exists_max_image I f v
    have b : I.erase p ⊆ A := (erase_subset _ _).trans i
    have l (x) (u : x ∈ I.erase p) : f x ≤ f p := e x (mem_of_mem_erase u)
    have w (y) (m : y ∈ A) (n : y ∉ I.erase p) : f p ≤ f y := by
      by_cases g : y = p
      · rw [g]
      exact a p r y m (fun z => n (mem_erase.mpr ⟨g,z⟩))
    have c := ih _ (erase_ssubset r) b fun x u y m n => (l x u).trans (w y m n)
    exact (insert_erase r) ▸ Scan.step c (notMem_erase p I) (h _ b p (i r) l w)

def degree (d : ℕ) := (((2*1+1)^d)^2:ℕ)

lemma incident_count (q : Short 1 E) (x : Site d) :
    (E.filter fun e => x ∈ ends e).card ≤ degree d := by
  have r := q.degree x
  let s := (univ.filter fun e : E => x ∈ ends e.val)
  have h : (E.filter fun e => x ∈ ends e) ⊆ s.image Subtype.val := by
    intro e m
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact mem_image.mpr ⟨⟨e,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans r)

lemma meet_count (q : Short 1 E) (u : ∀ e ∈ cuts E W, ∃ x ∈ I, x ∈ ends e) :
    (cuts E W).card ≤ I.card * degree d := by
  let m := fun x => E.filter fun e => x ∈ ends e
  have b : cuts E W ⊆ I.biUnion m := by
    intro e k
    obtain ⟨x,r,y⟩ := u e k
    exact mem_biUnion.mpr ⟨x,r,mem_filter.mpr ⟨(mem_filter.mp k).1,y⟩⟩
  exact (card_le_card b).trans (card_biUnion_le_card_mul _ _ _ fun x _ => incident_count q x)

end Grid
end Magnets
