import Gibbs.Seams.Avoid

/-! # A single tape for two endpoints, even when only one endpoint constrains it -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
namespace Gibbs.Seams
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}

theorem double_avoid (n : ℕ) (e : color w p = color w₀ q)
    (d : Pruning.Small D) (j : Pruning.Small E) (x : 𝔹) :
    ∃ v, Word (n+1) (color w p) v x ∧ Avoids n w D p v ∧ Avoids n w₀ E q v := by
  let A := forbidden w p D
  let B' := forbidden w₀ q E
  have i : (A ∪ B').card < 64 := by
    have l : A.card ≤ 8 := few _ _ d
    have r : B'.card ≤ 8 := few _ _ j
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  obtain ⟨a,h,v⟩ := spare x _ i
  refine ⟨_,write_word n _ h,write_avoids _ (fun i u => v i (mem_union_left _ u)),?_⟩
  rw [e]
  exact write_avoids _ (fun i u => v i (mem_union_right _ u))

def uses (n : ℕ) (P : Pane) (g : Gate) (w : Style) (p : Dir) :=
  g.live p ∧ Active n w P.retains

theorem common (e : color w p = color w₀ q)
    (d : Pruning.Small D) (j : Pruning.Small E)
    (r : uses n P g w p → uses n U g₀ w₀ q →
      decoded n w g f p = decoded n w₀ g₀ b₀ q) :
    ∃ v, Demand n w g P D f p v ∧ Demand n w₀ g₀ U E b₀ q v := by
  let x := if uses n P g w p then decoded n w g f p else decoded n w₀ g₀ b₀ q
  obtain ⟨v,m,a,b⟩ := double_avoid n e d j x
  refine ⟨v,Demand.of_word a m (fun l h => if_pos ⟨l,h⟩),Demand.of_word b (by rw [← e];exact m) ?_⟩
  intro i k
  unfold x
  split
  · exact r ‹_› ⟨i,k⟩
  · rfl

end Gibbs.Seams
