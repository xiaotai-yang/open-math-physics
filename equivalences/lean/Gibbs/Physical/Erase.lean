import Gibbs.Physical.Fault

/-! # Read the old spins off the repair region and zero on the patch -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}

abbrev Fixed (G : Pt → Gate) (P : Pruning.Pane) (s : Bits Λ) (m : Site 2) (o : ℕ) (u : Canvas) :=
  Dilation.Fixed G P (field s) (center m) (o+2 : ℤ) (radius o) u

lemma erased (a : Fixed G P s m o u) (h : m ∈ X) (j : Small X o) :
    Match X (write X s u) (zeros Λ) := by
  intro x i
  by_cases k : ∃ e, pin e = x.val
  · obtain ⟨e,l⟩ := k
    obtain ⟨c,p,rfl⟩ := incident e
    have v := a.hide c (close (port_mem _ p) (l.symm ▸ j m h x i))
    have b : u (tap c p) = 0 := congrFun v p
    rcases x with ⟨x,t⟩
    dsimp only at l
    subst x
    rw [write_at,b,Parity.at_zero]
    decide
  rw [write,dif_neg k,if_pos i,Parity.at_zero]

lemma outside (a : Fixed G P s m o u) (h : m ∈ X) (ho : 0 < o) :
    Match (Λ \ hood Λ X (budget*o)) (write X s u) s := by
  intro x i
  have j := (mem_sdiff.mp i).2
  have v : x.val ∉ X := fun l => j (mem_hood.mpr ⟨x.property,_,l,near_self _ _⟩)
  by_cases k : ∃ e, pin e = x.val
  · obtain ⟨e,l⟩ := k
    obtain ⟨c,p,rfl⟩ := incident e
    have d : ¬NearBy (center m) (radius o) c := by
      intro y
      exact j (mem_hood.mpr ⟨x.property,m,h,l ▸ confines (port_mem c p) y (covers ho)⟩)
    have b : u (tap c p) = field s (tap c p) := congrFun (a.keep _ d) p
    rcases x with ⟨x,t⟩
    dsimp only at l
    subst x
    rw [write_at,b,field_at _ t,boolean_value]
  rw [write,dif_neg k,if_neg v]

end Gibbs.Physical
