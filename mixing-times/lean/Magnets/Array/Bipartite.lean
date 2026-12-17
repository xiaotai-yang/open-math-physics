import Magnets.Decode.Normal

/-! # Every mixed word of length two or three has a leaf -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
namespace ArrayModel
variable {e₁ e₂ e₃ : Edge d} {P D₁ : Site d → Op (Bits Λ)}
  {V₁ V₂ C₀ S₁ L₁ : Edge d → Op (Bits Λ)} {δ m : ℝ}


def height (x : Site d) := ∑ i, x i
def even (x : Site d) := decide (height x % 2 = 0)

lemma advance (i : Fin d) (x : Site d) : height (step x i) = height x + 1 := by
  unfold height step
  rw [sum_add_distrib];simp

lemma rises (h : e ∈ axial Q) : height e.2 = height e.1 + 1 := by
  obtain ⟨i,l⟩ := (mem_axial.mp h).2
  rw [l,advance]

lemma opposite (h : e ∈ axial Q) : even e.1 ≠ even e.2 := by
  simp only [even,rises h,ne_eq,decide_eq_decide]
  omega

def endAt (e : Edge d) (b : Bool) : Site d := if even e.1 = b then e.1 else e.2

lemma at_end (e : Edge d) (b : Bool) : endAt e b ∈ ends e := by
  rw [endAt];split
  · exact left_in _
  exact right_in _

lemma at_color (h : e ∈ axial Q) (b : Bool) : even (endAt e b) = b := by
  rw [endAt]
  have a := opposite h
  split
  · assumption
  cases b <;> cases f : even e.1 <;> cases g : even e.2 <;> simp_all

lemma sole {b₀ : Bool} (h : e ∈ axial Q) (m : x ∈ ends e) (v : even x = b₀) :
    x = endAt e b₀ := by
  rw [←v,endAt]
  rcases mem_ends.mp m with rfl|rfl
  · simp
  simp [opposite h]

lemma endpoints_inj (p : e ∈ axial Q) (q : e₁ ∈ axial Q)
    (a : ∀ b, endAt e b = endAt e₁ b) : e = e₁ := by
  have k (x : Site d) (h : x ∈ ends e) : x = e₁.1 ∨ x = e₁.2 := by
    rw [sole p h rfl,a]
    exact mem_ends.mp (at_end _ _)
  obtain u|u := k _ (left_in e) <;> obtain v|v := k _ (right_in e)
  · exact (axial_ne p (u.trans v.symm)).elim
  · exact Prod.ext u v
  · have i := rises p
    rw [u,v,rises q] at i
    omega
  exact (axial_ne p (u.trans v.symm)).elim

def HasLeaf (e f g : Edge d) := ∃ x ∈ ends e, x ∉ ends f ∧ x ∉ ends g

lemma leaf_at {b : Bool} (p : e ∈ axial Q) (q : e₁ ∈ axial Q) (l : e₂ ∈ axial Q)
    (h : endAt e b ≠ endAt e₁ b) (k : endAt e b ≠ endAt e₂ b) : HasLeaf e e₁ e₂ :=
  ⟨_,at_end _ b,fun m => h (sole q m (at_color p b)),fun m => k (sole l m (at_color p b))⟩

lemma pair_leaf (p : e ∈ axial Q) (q : e₁ ∈ axial Q) (h : e ≠ e₁) :
    ∃ x ∈ ends e, x ∉ ends e₁ := by
  obtain ⟨b,v⟩ := not_forall.mp (mt (endpoints_inj p q) h)
  exact ⟨_,at_end _ b,fun m => v (sole q m (at_color p b))⟩

lemma leaf (p : e ∈ axial Q) (q : e₁ ∈ axial Q) (l : e₂ ∈ axial Q)
    (h : ¬(e=e₁ ∧ e₁=e₂)) : HasLeaf e e₁ e₂ ∨ HasLeaf e₁ e e₂ ∨ HasLeaf e₂ e e₁ := by
  have r : ∃ b, ¬(endAt e b = endAt e₁ b ∧ endAt e₁ b = endAt e₂ b) :=
    not_forall.mp (fun j => h ⟨endpoints_inj p q (fun b => (j b).1),
      endpoints_inj q l (fun b => (j b).2)⟩)
  obtain ⟨b,j⟩ := r
  by_cases a : endAt e b = endAt e₁ b
  · have v : endAt e₁ b ≠ endAt e₂ b := fun t => j ⟨a,t⟩
    exact .inr (.inr (leaf_at l p q (a ▸ v.symm) v.symm))
  by_cases t : endAt e b = endAt e₂ b
  · exact .inr (.inl (leaf_at q p l (Ne.symm a) (by rw [←t];exact Ne.symm a)))
  exact .inl (leaf_at p q l a t)

end ArrayModel
end Chiral
end Magnets
