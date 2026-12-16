import Gibbs.Terminals.Reading

/-! # Prescribe both terminal words independently at fixed logical value -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
namespace Gibbs.Terminals
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}

def encoding (k : ℕ) (b : Bool) := regular k (side b) 1

lemma encoded (k : ℕ) (b : Bool) : Word k (side b) (encoding k b) 1 := regular_word _ _ _

theorem prescribe {V : Bool → Tape} (h : ∀ b, Word k (side b) (V b) 1) :
    ∃ u : Bits (square k), (model k).read u = ∅ ∧
      ∀ b, On (length k) (tape k b u) (V b) := by
  let T : Dir → Tape := fun p => V p.2
  have e : Preset k plain wire T (fun _ => 1) := by
    refine ⟨channel.mpr rfl,?_⟩
    rintro ⟨a,b⟩ i
    change a = true at i
    subst a
    rw [tag];exact h b
  obtain ⟨f,a,i⟩ := e.realize
  refine ⟨_,ground a (zeros _),fun b x l t => ?_⟩
  rw [tape,border,write_exact (band_sub _ _ (access b l t))]
  exact i (side b) _ l t

theorem symmetry (k : ℕ) : ∃ u : Bits (square k), (model k).read u = ∅ ∧
    ∀ b, Word k (side b) (tape k b u) 1 := by
  obtain ⟨u,h,y⟩ := prescribe (encoded k)
  exact ⟨u,h,fun b => (encoded k b).change (y b).symm⟩

end Gibbs.Terminals
