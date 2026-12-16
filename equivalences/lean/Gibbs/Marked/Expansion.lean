import Gibbs.Marked.Flow

/-! # A positive finite expansion around a commuting interaction -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

variable {p q : ℝ}

structure Expansion (Λ : Region d) (D V : Interaction d) (k : ℕ) (p : ℝ)
    (Y : Region d → Op (Bits Λ)) : Prop where
  empty : Y ∅ = 1
  local_op : ∀ U ⊆ Λ, Supported U (Y U)
  factors : Factors (space d k) Λ Y
  bound : ∀ U ⊆ Λ, ‖Y U‖ ≤ 2^U.card
  pos : HermitianOn Λ V → ∀ U ⊆ Λ, 0 ≤ Y U
  formula : Z (pay p Y) Λ = ((1+p)^Λ.card) • relative (total Λ D) (total Λ V)

lemma sparse_id (Λ : Region d) : Polymer.Sparse id Λ := by
  intro x
  have k : (Λ.filter fun y => id y = x) ⊆ {x} :=
    fun _ i => mem_singleton.mpr (mem_filter.mp i).2
  exact (card_le_card k).trans (by simp)

theorem expand (a : Base Λ D k J) (g : Boxes Λ V k b box)
    (n : 0 < p) (s : within d k p q) (v : Incident Λ V (tolerance J b q)) :
    Expansion Λ D V k p (corrected p (function Λ D V box)) := by
  have z : path Λ D V box 0 = fun _ => 1 := funext fun _ => frame_zero _ _
  have e : path Λ D V box 1 = function Λ D V box := funext fun _ => frame_one _ _
  have m := (dynamics Λ D V box).major s.1 s.2.1 g.bound (limit g a s.1 v) z
    (by rw [e];exact g.empty D)
  rw [e] at m
  obtain ⟨h,f,k',u⟩ := s.prepare n (sparse_id Λ) (g.factors a) (g.empty D) m
  refine ⟨h,fun _ _ => corrected_local (fun T _ => g.locality a T) p,f,k',
    fun j => u (fun _ _ => hermitian a j box _),?_⟩
  rw [integrate n,g.full D]
  rfl

/-- The probability parameter can be fixed before specifying the new range.
No commutation of the changes with the reference or one another is required. -/
theorem uniform (d k : ℕ) (J : ℝ) {p : ℝ} (n : 0 < p) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Λ : Region d} {D V : Interaction d},
      Base Λ D k J → RangeOn Λ V r → Incident Λ V δ →
        ∃ Y, Expansion Λ D V k p Y := by
  obtain ⟨q,s⟩ := within_exists d k n
  refine ⟨_,tolerance_pos J (volume d k r) s.1,?_⟩
  intro Λ D V a l v
  obtain ⟨box,g⟩ := boxes a.cube k l
  exact ⟨_,expand a g n s v⟩


end Gibbs.Marked
