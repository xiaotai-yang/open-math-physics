import Gibbs.Grid.Gate

/-! # Applying the gates for one color -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Grid
variable {d z M R r s a k : ℕ} {Λ I S Q T U P A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {p q : Site d} {ρ σ : State (Block H)}

abbrev Process (H : Sample d) := State (Block H) → State (Block H)

inductive Layer (H : Sample d) (z r : ℕ) (X : Region d) (ε : ℝ) :
    Region d → Process H → Prop where
  | start : Layer H z r X ε ∅ id
  | step {P : Region d} {p : Site d} {f : Process H} (i : p ∉ P)
      (b : Layer H z r X ε P f) (g : Gate H z r X p ε) :
      Layer H z r X ε (insert p P) (g.send ∘ f)

lemma exists_layer (u : Patches F a s ε) (v : H ∈ F) (h : 40*s ≤ z)
    (j : 6*z ≤ a*s) (X P : Region d) :
    ∃ f, Layer H z (40*s) X ε P f := by
  induction P using Finset.induction_on with
  | empty => exact ⟨_,.start⟩
  | @insert p P i e =>
    obtain ⟨f,b⟩ := e
    obtain ⟨g⟩ := exists_gate (p := p) (X := X) u v h j
    exact ⟨_,.step i b g⟩

def Controls (H : Sample d) (ρ : State (Block H)) (X S : Region d) (δ : ℝ) :=
  ∀ ⦃I : Region d⦄ (i : I ⊆ H.sites), I ⊆ X → I ⊆ S → Accurate ρ (reference H) i δ

lemma Controls.shrink (k : Controls H ρ X S δ) (l : I ⊆ S) : Controls H ρ X I δ :=
  fun _ i u h => k i u (h.trans l)

lemma Tracks.miss (t : Tracks Λ z r X (insert p P) Y)
    (j : Separate Λ z (insert p P)) (g : p ∉ P)
    (b : Disjoint Y (wide Λ z p)) : Tracks Λ z r X P Y :=
  t.shrink j g (fun _ i => mem_union_left _ (mem_sdiff.mpr ⟨i,disjoint_left.mp b i⟩))

lemma misses (e : 0 ≤ ε) :
    (touches Λ z P Y).card * ε ≤ (touches Λ z (insert p P) Y).card * ε :=
  mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_insert _ _)))) e

end Grid
end Gibbs
