import Gibbs.Grid.Layer

/-! # The error of a layer counts only boxes that meet the test -/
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

variable {f : Process H}

theorem Layer.error (l : Layer H z r X ε P f) (e : 0 ≤ ε)
    (j : Separate H.sites z P) (t : Tracks H.sites z r X P Y)
    (y : Y ⊆ H.sites) (k : Controls H ρ X (zone H.sites z P Y) δ) :
    Accurate (f ρ) (reference H) y (δ+(touches H.sites z P Y).card * ε) := by
  induction l generalizing Y with
  | start =>
    have x := t.covered
    simp at x
    simpa [touches] using k y x subset_union_left
  | @step P p f i _ g ih =>
    by_cases b : Disjoint Y (wide H.sites z p)
    · have a := ih (j.sub (subset_insert p P)) (t.miss j i b) y
        (k.shrink (zone_mono (subset_insert _ _)))
      have m := Within.trans (g.untouched y b (f ρ)) a
      refine Within.relax m ?_
      rw [zero_add]
      exact add_le_add_right (misses e) _
    · obtain ⟨c,m⟩ := j.cone i b (before_union (X := X))
      have a := ih (j.sub (subset_insert p P)) (t.shrink j i (Subset.refl _))
        (before_sub y) (k.shrink c)
      have w := g.certify t (mem_insert_self p P) y a
      have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr m) e
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at v
      refine Within.relax w ?_
      rw [add_assoc]
      exact add_le_add_right v _

def LocalError (H : Sample d) (ρ : State (Block H)) (X : Region d) (s : ℕ) (δ : ℝ) :=
  ∀ ⦃Y : Region d⦄ (y : Y ⊆ H.sites), Y ⊆ X → Small Y s → Accurate ρ (reference H) y δ

def count (d M : ℕ) := (2*(M+6)+1)^d

theorem Layer.bound (l : Layer H z r X ε P f) (e : 0 ≤ ε)
    (j : Separate H.sites z P) (h : 0 < z)
    (v : S ⊆ trim H.sites X r ∪ P.biUnion (box H.sites z))
    (k : LocalError H ρ X ((M+12)*z) δ) :
    LocalError H (f ρ) S (M*z) (δ+count d M * ε) := by
  intro Y y u b
  have a : Controls H ρ X (zone H.sites z P Y) δ :=
    fun _ i o t => k i o (small_fatten (t := 6) b (t.trans (zone_sub y)))
  exact Within.relax (l.error e j (tracks j (u.trans v)) y a)
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (touch_card h b)) e) _)

end Grid
end Gibbs
