import Gibbs.Circuit.Transport

/-! # A single edge assignment realizes all the inputs and loop values -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

def write (w : Style) (g : Gate) (a : Assignment) (o : Test → 𝔹) : Canvas :=
  fun e =>
    if h : ∃ s, Feed w s e then a h.choose
    else if l : ∃ t, Rail t e then flow w g a o l.choose e
    else 0

lemma write_feed (h : Feed w s e) :
    write w g a o e = a s := by
  let r : ∃ u, Feed w u e := ⟨s,h⟩
  rw [write,dif_pos r,Feed.unique r.choose_spec h]

lemma write_rail (h : Rail t e) :
    write w g a o e = flow w g a o t e := by
  let r : ∃ j, Rail j e := ⟨t,h⟩
  have u : ¬∃ s, Feed w s e := by
    rintro ⟨_,v⟩
    exact v.no_rail t h
  rw [write,dif_neg u,dif_pos r,Rail.unique r.choose_spec h]

lemma write_across (w : Style) (g : Gate) (a : Assignment) (o : Test → 𝔹) (t : Test) :
    across (write w g a o) t w = a := by
  funext s
  rw [across,ports,write_feed (passed w s t)]

lemma response (d : check g a t = 0) (n : p ≠ q)
    (l : Rail t (tap c p)) (r : Rail t (tap c q)) :
    write w g a o (tap c p) + write w g a o (tap c q) =
      changeAt w g t c (ports (write w g a o) c west) := by
  rw [write_rail l,write_rail r]
  by_cases b : Main t c
  · have e : c = (col t,c.2) := Prod.ext b.1 rfl
    have h : flow w g a o t (tap c south) + flow w g a o t (tap c north) =
        changeAt w g t c (ports (write w g a o) c west) := by
      rw [e,main_step,change_across,write_across]
    rcases vertical b l with rfl|rfl <;> rcases vertical b r with rfl|rfl
    · exact (n rfl).elim
    · exact h
    · exact (add_comm _ _).trans h
    · exact (n rfl).elim
  · rw [plain d b,plain d b,double,idle b]

lemma write_ok (h : ∀ t, check g a t = 0)
    (l : ∀ s, Pin w c s → a s = 0) (o : Test → 𝔹) :
    (device w g c).ok (ports (write w g a o) c) := by
  refine local_ok (fun s v => ?_) (fun s _ p q i j => ?_) (fun t _ _ v i j => response (h t) v i j)
  · rw [ports,v.2,write_feed (tip_ray v.1)]
    exact l _ v
  · exact (write_feed i).trans (write_feed j).symm


end Gibbs.Circuit
