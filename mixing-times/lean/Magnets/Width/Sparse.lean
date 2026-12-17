import Magnets.Width.Absorb

/-! # Deterministic upper bounds for small clusters and thin vertical clusters -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}
variable {L N : ℝ}

open Grid Islands
def Sparse (Λ : Region d) (E : Finset (Edge d)) (m : ℝ) :=
  ∀ x ∈ Λ, ∃ I ⊆ Λ, x ∈ I ∧ Sealed E I ∧ (I.card:ℝ) ≤ m

def Thin (Λ : Region d) (E : Finset (Edge d)) (m : ℝ) :=
  ∃ (label : Site d → Region (d-1)) (z : Fin d), (∀ e ∈ E, label e.1 = label e.2) ∧
    ∀ p ∈ Λ, ((layer Λ label z p).card:ℝ) ≤ m

lemma within_axial (f : E ⊆ axial Λ) (I : Region d) : inside E I ⊆ axial I := by
  intro e g
  exact mem_axial.mpr ⟨⟨inside_ok _ g (left_in _),inside_ok _ g (right_in _)⟩,
    (mem_axial.mp (f (inside_sub g))).2⟩

lemma Thin.width (f : E ⊆ axial Λ) (k : Thin Λ E m) (v : 0 ≤ m) :
    Width Λ E (m * degree d) := by
  obtain ⟨l,z,h,b⟩ := k
  have a : Width Λ E (((⌊m⌋₊ + (∅ : Region d).card)*degree d:ℕ):ℝ) :=
    sweeps (fun e g => axial_short Λ _ (f g)) (fun e g => axial_internal Λ _ (f g))
      l z ∅ ⌊m⌋₊ (fun e g => .inl (h e g)) (fun p g => Nat.le_floor (b p g))
  refine a.mono (Subset.refl _) ?_
  rw [card_empty,add_zero,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le v) (by positivity)

lemma Sparse.blocks (u : 2 ≤ d) (p : 1 ≤ L) (k : 0 ≤ m) (e : E ⊆ axial Λ)
    (h : Sparse Λ E (m*L)) :
    Blocks Λ E (m*L) (slope d m * surface d L) := by
  intro x a
  obtain ⟨I,b,v,s,t⟩ := h x a
  exact ⟨I,b,v,s,t,surface_width (by omega) p k t (within_axial e I)⟩

lemma Thin.blocks (f : E ⊆ axial Λ) (k : Thin Λ E m) (v : 0 ≤ m) :
    Blocks Λ E Λ.card (m * degree d) := by
  intro z a
  have i : Internal Λ E := fun e b => axial_internal Λ _ (f b)
  have b : Sealed E Λ := fun e x => iff_of_true (i e x (left_in _)) (i e x (right_in _))
  exact ⟨Λ,Subset.refl _,a,b,le_rfl,by rw [inside_eq i]; exact k.width f v⟩

end Magnets
