import Gibbs.Response.Comparison
import Gibbs.Geometry.Assembly
import Gibbs.Geometry.Decay

/-! # Fixed patches with centres in an arbitrary region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}
variable [Nonempty μ]
variable {x y : Site d} {U V : Region d} {i : I ⊆ Λ}

def patch (Λ : Region d) (ℓ : ℕ) (x : Site d) := hood Λ {x} ℓ

lemma near_patch : y ∈ patch Λ ℓ x ↔ y ∈ Λ ∧ Near ℓ x y := by
  simp [patch,mem_hood]

lemma size_patch (Λ : Region d) (ℓ : ℕ) (x : Site d) :
    (patch Λ ℓ x).card ≤ (2*ℓ+1)^d := by
  simpa only [card_singleton,one_mul] using hood_card Λ {x} ℓ

lemma nonempty_patch (ℓ : ℕ) (h : x ∈ Λ) : (patch Λ ℓ x).Nonempty :=
  ⟨x,near_patch.mpr ⟨h,near_self _ _⟩⟩

lemma range_patch (Λ : Region d) (ℓ : ℕ) (x : Site d) :
    Small (patch Λ ℓ x) (2*ℓ) := by
  intro y l z m
  rw [two_mul]
  exact (near_patch.mp l).2.symm.trans (near_patch.mp m).2

lemma touching (I Λ : Region d) (ℓ : ℕ) (y : Site d) :
    (univ.filter fun x : I => y ∈ patch Λ ℓ x.val).card ≤ (2*ℓ+1)^d := by
  let h := univ.filter fun x : I => y ∈ patch Λ ℓ x.val
  have v : h.image Subtype.val ⊆ ball y ℓ := by
    intro z j
    obtain ⟨x,k,rfl⟩ := mem_image.mp j
    exact mem_ball.mpr (near_patch.mp (mem_filter.mp k).2).2.symm
  exact (card_image_of_injective h Subtype.val_injective).symm.le.trans
    ((card_le_card v).trans_eq (ball_card y ℓ))

lemma separated (e : 2*ℓ+r < radius (singleton_nonempty x) y) :
    Apart r (patch Λ ℓ x) (patch Λ ℓ y) := by
  intro z a w b h
  apply (not_le.mpr e)
  have k := ((near_patch.mp a).2.trans h).trans (near_patch.mp b).2.symm
  exact radius_le _ (mem_singleton_self _) (k.mono (by omega))

abbrev Fields (Λ I : Region d) (ℓ : ℕ) := ∀ x : I, Op (Bits (patch Λ ℓ x.val))
abbrev embed (Λ : Region d) (ℓ : ℕ) (x : Site d) :=
  localOp (hood_sub : patch Λ ℓ x ⊆ Λ)

def combined (Y : Fields Λ I ℓ) := ∑ x : I, embed Λ ℓ x.val (Y x)

end Gibbs.Response
