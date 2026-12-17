import Magnets.Width.Order

/-! # Sweep each strip by height. A cut meets a single layer or an exceptional vertex. -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

namespace Grid
variable {α β : Type} [DecidableEq α] {A : Finset α}

lemma slice_test [LinearOrder β] {u v w : β} {x y z : ℤ}
    (h : toLex (u,x) ≤ toLex (w,z)) (k : toLex (w,z) ≤ toLex (v,y))
    (a : u = v) (c : y-x ≤ 1) :
    (u = w ∧ x = z) ∨ (v = w ∧ y = z) := by
  simp only [Prod.Lex.toLex_le_toLex] at h k
  subst v
  rcases h with h|⟨e,h⟩
  · exact ((k.elim le_of_lt (fun b => b.1.le)).not_gt h).elim
  subst w
  have g := (k.resolve_left (lt_irrefl _)).2
  simp only [true_and]
  omega

open Classical in
def layer (Λ : Region d) (label : Site d → β) (z : Fin d) (p : Site d) :=
  Λ.filter fun x => label x = label p ∧ x z = p z

lemma in_layer {f : Site d → β} {z : Fin d} {p : Site d} :
    x ∈ layer Λ f z p ↔ x ∈ Λ ∧ f x = f p ∧ x z = p z := by
  classical
  exact mem_filter

lemma sweeps (q : Short 1 E) (a : Internal Λ E)
    (label : Site d → β) (z : Fin d) (W : Region d) (k : ℕ)
    (h : ∀ e ∈ E, label e.1 = label e.2 ∨ e.1 ∈ W ∨ e.2 ∈ W)
    (v : ∀ p ∈ Λ, (layer Λ label z p).card ≤ k) :
    Width Λ E (((k + W.card) * degree d : ℕ):ℝ) := by
  classical
  letI := IsWellOrder.linearOrder (α:=β) WellOrderingRel
  let key := fun x => toLex (label x, x z)
  apply ordered key
  intro U _ p i l r
  have w (e) (b : e ∈ cuts E U) : ∃ x ∈ layer Λ label z p ∪ W, x ∈ ends e := by
    obtain ⟨j,m⟩ := mem_filter.mp b
    have d₁ := a e j (left_in _)
    have d₂ := a e j (right_in _)
    have s := q e j z
    rcases h e j with f|f|f
    · have g : (label e.1 = label p ∧ e.1 z = p z) ∨ (label e.2 = label p ∧ e.2 z = p z) := by
        by_cases t : e.1 ∈ U
        · have n : e.2 ∉ U := fun k => m (iff_of_true t k)
          exact slice_test (l _ t) (r _ d₂ n) f (by omega)
        have k : e.2 ∈ U := of_not_not fun n => m (iff_of_false t n)
        exact (slice_test (l _ k) (r _ d₁ t) f.symm (by omega)).symm
      rcases g with g|g
      · exact ⟨_,mem_union_left _ (in_layer.mpr ⟨d₁,g⟩),left_in _⟩
      exact ⟨_,mem_union_left _ (in_layer.mpr ⟨d₂,g⟩),right_in _⟩
    · exact ⟨_,mem_union_right _ f,left_in _⟩
    exact ⟨_,mem_union_right _ f,right_in _⟩
  exact Nat.cast_le.mpr ((meet_count q w).trans (Nat.mul_le_mul_right _
    ((card_union_le _ _).trans (Nat.add_le_add_right (v p i) _))))

end Grid
end Magnets
