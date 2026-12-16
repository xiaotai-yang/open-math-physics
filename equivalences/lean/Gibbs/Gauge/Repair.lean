import Gibbs.Gauge.Margin

/-! # Both repair properties on every cubic restriction -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

variable {b : Bans d} {w : ℕ}

lemma copy (s : Bits (cube x w)) (l : Sparse b w) (q : C ⊆ cube x w)
    (m : C.Nonempty) (u : Small C (50*C.card)) (p : Room (cube x w) C (120*C.card))
    (e : Disjoint ((code (box b x w) I _).read s) (hood (cube x w) C (120*C.card))) :
    ∃ t, (code (box b x w) I (cube x w)).read t = ∅ ∧
      Match (hood (cube x w) C 2) t s ∧ Lives (hood (cube x w) C 6) t := by
  have r := room_width q m p
  have := card_pos.mpr m
  obtain ⟨z,h⟩ := m
  let V := cap (box b x w) z (50*C.card+2+1)
  have j : Forms.Sub V (box b x w) := sub_cap _ _ _
  have a : Single V I := cap_single l (by omega)
  have g := holds b x w
  have o : ∀ y, Active V y → flux (box b x w) I s y = 0 := by
    intro y y'
    by_contra t
    exact disjoint_left.mp e ((read_flux g).mpr t)
      (mem_hood.mpr ⟨g _ (j.active y'),z,h,(cap_inside y').mono (by omega)⟩)
  obtain ⟨f,v,k⟩ := local_potential (input_typed _ I s) j a o
  obtain ⟨t,y,d,b'⟩ := cutoff (X := hood (cube x w) C 2) (s := s) g v
    (fun _ i w' => k _ (inner_cap u h i w'.1))
  refine ⟨t,y,d,fun x i => b' _ (fun l => i ?_)⟩
  obtain ⟨x',s',a',n⟩ := mem_hood.mp l
  obtain ⟨_,z',h',y'⟩ := mem_hood.mp a'
  exact mem_hood.mpr ⟨x',z',h',(y'.trans n).mono (by decide)⟩

theorem repair (l : I.card = 3) (u : Sparse b w) :
    Repair (code (box b x w) I (cube x w)) 2 6 50 120 :=
  ⟨fun _ q m s p y => fill y l q m s p,fun _ q m s p y => copy y u q m s p⟩

lemma sizes : Sizes 2 6 50 120 480 := ⟨by decide,by decide,by decide,by decide⟩

theorem strong (l : I.card = 3) (u : Sparse b w) (g : Single (box b x w) I) :
    Bicolor.Strong (code (box b x w) I (cube x w)) 2 50 480 :=
  (repair l u).strong sizes (ground (holds _ _ _) g)

theorem weak (l : I.card = 3) (u : Sparse b w) :
    Bicolor.SplitAt (code (box b x w) I (cube x w)) 2 50 480 ∅ ∅ :=
  (repair l u).weak sizes


end Gibbs.Gauge
