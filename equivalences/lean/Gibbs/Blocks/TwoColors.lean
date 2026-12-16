import Gibbs.Blocks.Pass

/-! # The second pass is a first pass for the complementary configuration -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {d R s : ℕ} {Λ G X Y : Region d} {K c : ℝ}
  {A B C E M N : Finset (Region d)} {β : Type} [DecidableEq β]
  {lab : Region d → β} {f : Finset (Region d) → ℂ}

def after (B M N : Finset (Region d)) := (B ∪ M) ∪ N

lemma rest_union (h : Disjoint (B ∪ M) N) (n : N ⊆ E) :
    (E \ after B M N) ∪ N = E \ (B ∪ M) := by
  ext X
  simp only [after,mem_union,mem_sdiff]
  constructor
  · rintro (⟨x,y⟩|z)
    · exact ⟨x,fun t => y (.inl t)⟩
    exact ⟨n z,fun t => disjoint_left.mp h (mem_union.mpr t) z⟩
  intro t
  by_cases y : X ∈ N
  · exact .inr y
  exact .inl ⟨t.1,fun z => z.elim t.2 y⟩

lemma two_pass (p : Prices Λ G E R K c f) (w : R ≤ s) (b : B ⊆ E)
    (a : M ⊆ E) (n : N ⊆ E) (h : Disjoint (B ∪ M) N)
    (m : Batch Λ G s B M lab) (q : Batch Λ G s (E \ after B M N) N lab)
    {U : Finset β} (v : ∀ X ∈ M, lab X ∈ U) (u : ∀ X ∈ N, lab X ∈ U) :
    ‖f (after B M N)-f B‖ ≤ 2*(U.card:ℝ)*(K*exp (-c*s)) := by
  have g := pass p w b a m v
  have t := pass (reverse_price p) w sdiff_subset n q u
  rw [rest_union h n,compl_eq (union_subset b a),compl_eq (B:=after B M N) (union_subset (union_subset b a) n),
    norm_sub_rev] at t
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add t g).trans ?_)
  exact le_of_eq (by ring)

end Gibbs.Blocks
