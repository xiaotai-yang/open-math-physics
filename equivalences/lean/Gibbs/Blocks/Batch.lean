import Gibbs.Exchange.Diameter

/-! # A batch of separated blocks can be processed in any order -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {d R s : ℕ} {Λ G X Y : Region d} {K c : ℝ}
  {A B C E M N : Finset (Region d)} {β : Type} [DecidableEq β]
  {lab : Region d → β} {f : Finset (Region d) → ℂ}

structure Batch (Λ G : Region d) (s : ℕ) (B M : Finset (Region d))
    (lab : Region d → β) : Prop where
  same : ∀ X ∈ M, ∀ Y ∈ M, lab X = lab Y → ∀ x ∈ X, ∀ y ∈ Y, Near (200*s) x y
  safe : ∀ X ∈ M, hood Λ X (15*s) ⊆ G
  old : ∀ X ∈ M, ∀ Y ∈ B, Disjoint Y (hood Λ X (15*s))
  apart : ∀ X ∈ M, ∀ Y ∈ M, lab X ≠ lab Y → Disjoint Y (hood Λ X (15*s))

def done (B M : Finset (Region d)) (lab : Region d → β) (U : Finset β) :=
  B ∪ (M.filter fun X => lab X ∈ U)

lemma mem_done {U : Finset β} : X ∈ done B M lab U ↔ X ∈ B ∨ X ∈ M ∧ lab X ∈ U := by
  simp only [done,mem_union,mem_filter]

lemma done_grows {U V : Finset β} (t : U ⊆ V) : done B M lab U ⊆ done B M lab V := by
  intro X x
  exact mem_done.mpr ((mem_done.mp x).imp_right (fun h => ⟨h.1,t h.2⟩))

lemma done_sub (b : B ⊆ E) (m : M ⊆ E) (U : Finset β) : done B M lab U ⊆ E :=
  union_subset b ((filter_subset _ _).trans m)

lemma changed {U : Finset β} {u : β}
    (x : X ∈ done B M lab (insert u U) \ done B M lab U) : X ∈ M ∧ lab X = u := by
  obtain ⟨y,z⟩ := mem_sdiff.mp x
  have a := (mem_done.mp y).resolve_left (fun h => z (mem_done.mpr (.inl h)))
  exact ⟨a.1,(mem_insert.mp a.2).resolve_right (fun h => z (mem_done.mpr (.inr ⟨a.1,h⟩)))⟩

lemma Batch.clear (m : Batch Λ G s B M lab) {U : Finset β} {u : β} (h : u ∉ U) :
    Clear Λ G s (done B M lab U) (done B M lab (insert u U) \ done B M lab U) := by
  refine ⟨fun X x Y y => m.same X (changed x).1 Y (changed y).1
    ((changed x).2.trans (changed y).2.symm),fun X x => m.safe X (changed x).1,?_⟩
  intro X x Y y
  rcases mem_done.mp y with z|⟨z,t⟩
  · exact m.old X (changed x).1 Y z
  exact m.apart X (changed x).1 Y z (fun a => h ((a.symm.trans (changed x).2) ▸ t))

end Gibbs.Blocks
