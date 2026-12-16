import Gibbs.Gauge.Box

/-! # Convert room in a cube into space in every coordinate -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

variable {b : Bans d} {w : ℕ}

lemma long_box (l : 2*a+2 < w) : Long (box b x w) I z a := by
  intro i _
  by_cases h : x i + 1 < z i - a
  · refine ⟨x i + x i % 2,?_,?_⟩
    · unfold Line.vertex Line.allows
      dsimp [box];omega
    · omega
  · refine ⟨x i + w - (x i + w) % 2,?_,?_⟩
    · unfold Line.vertex Line.allows
      dsimp [box];omega
    · omega

lemma room_width (u : C ⊆ cube x w) (n : C.Nonempty) (p : Room (cube x w) C a) :
    a < w := by
  obtain ⟨z,h⟩ := n
  obtain ⟨y,j,k⟩ := p
  exact lt_of_not_ge fun e => k _ h ((cube_small _ _ _ (u h) _ j).mono e)

lemma fill (s : Bits (cube x w)) (l : I.card = 3) (q : C ⊆ cube x w)
    (m : C.Nonempty) (u : Small C (50*C.card)) (p : Room (cube x w) C (120*C.card))
    (e : (code (box b x w) I _).read s ∩ hood (cube x w) C 50 ⊆ C) :
    ∃ t, (code (box b x w) I (cube x w)).read t = (code (box b x w) I _).read s ∩ C ∧
      Lives (hood (cube x w) C (120*C.card)) t := by
  have r := room_width q m p
  have := card_pos.mpr m
  obtain ⟨z,h⟩ := m
  obtain ⟨t,f,g⟩ := defect (holds b x w) l (long_box (by omega)) h u (by decide) e
  exact ⟨t,f,fun _ i => g _ (fun j => i (hood_mono (by omega) j))⟩

lemma inner_cap (n : Small C a) (h : z ∈ C) (j : y ∈ hood Λ C 2) (q : Active W y) :
    Active (cap W z (a+2+1)) y := by
  obtain ⟨_,x,u,v⟩ := mem_hood.mp j
  exact cap_active q ((n _ h _ u).trans v)


end Gibbs.Gauge
