import Gibbs.Physical.Addresses

/-! # A fixed-size assigned support for the terms at one cell -/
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

def origin (c : Pt) : Site 2 := address (tile scale c (0,0))
def foot (c : Pt) := cube (origin c) stride

lemma origin_at (c : Pt) (a : Bool) : origin c (axis a) = scale*atAxis c a := by
  cases a <;> simp [origin,tile,atAxis]

lemma member : m ∈ foot c ↔
    ∀ a, scale*atAxis c a ≤ m (axis a) ∧ m (axis a) ≤ scale*atAxis c a+scale := by
  rw [foot,mem_cube]
  constructor
  · intro h a
    simpa only [origin_at,scale] using h (axis a)
  intro h i
  obtain ⟨b,rfl⟩ := axis_all i
  rw [origin_at]
  exact h b

lemma socket_mem (c : Pt) (R : Rule) : socket c R ∈ foot c := by
  apply member.mpr
  intro a
  have := (inset R).axis a
  rw [socket,read_address,view_axis]
  omega

lemma port_mem (c : Pt) (p : Dir) : pin (tap c p) ∈ foot c := by
  apply member.mpr
  intro a
  have := at_least
  rcases Bool.eq_or_eq_not a p.1 with rfl|rfl
  · rw [show p.1 = (tap c p).1 from rfl,pin_low]
    simp only [tap,mul_add]
    cases p.2 <;> simp [up] <;> omega
  rw [show p.1 = (tap c p).1 from rfl,pin_high]
  simp only [tap,cross]
  omega

lemma foot_size (c : Pt) : Small (foot c) stride := cube_small _ _
lemma foot_nonempty (c : Pt) : (foot c).Nonempty := ⟨_,socket_mem _ 0⟩

lemma foot_sub : foot c ⊆ cube m i ↔ ∀ a, m (axis a) ≤ scale * atAxis c a ∧
    scale*atAxis c a + scale ≤ m (axis a) + i := by
  constructor
  · intro h a
    have s : origin c ∈ foot c := mem_cube.mpr fun _ => ⟨le_rfl,by omega⟩
    have u : (fun j => origin c j + stride) ∈ foot c :=
      mem_cube.mpr fun _ => ⟨by omega,le_rfl⟩
    rw [← origin_at]
    exact ⟨(mem_cube.mp (h s) _).1,(mem_cube.mp (h u) _).2⟩
  intro h x k
  refine mem_cube.mpr fun j => ?_
  obtain ⟨b,rfl⟩ := axis_all j
  exact ⟨(h b).1.trans (member.mp k b).1,(member.mp k b).2.trans (h b).2⟩

end Gibbs.Physical
