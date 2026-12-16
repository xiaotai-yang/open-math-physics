import Gibbs.Circuit.Blank

/-! # Fill every test while hiding any observed two by two patch -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

variable {D : Finset Pt}

lemma Hidden.loop (h : Hidden w g a D) (i : c ∈ D) (e : Close z c)
    (k : check g a t = 0) (l : Rail t (tap c p)) :
    flow w g a (offset w g a z) t (tap c p) = 0 := by
  by_cases b : Main t c
  · have u : p.1 = true := by rcases vertical b l with rfl|rfl <;> rfl
    have j := b.1
    unfold Close at e
    rw [flow,tap,offset,if_pos (show z.1 ≤ col t ∧ col t ≤ z.1+1 by omega)]
    dsimp only
    rw [if_pos (show p.1 = true ∧ cross c p.1 = col t from ⟨u,by rw [u];exact j⟩),
      show atAxis c p.1 = c.2 by rw [u];rfl,h.equal i t (by exact e),double]
  rw [plain k b,off_origin a k e l b]

lemma Hidden.output (h : Hidden w g a D) (i : c ∈ D) (e : Close z c)
    (k : ∀ t, check g a t = 0) (v : (device w g c).live p) :
    ports (write w g a (offset w g a z)) c p = 0 := by
  rcases v with ⟨s,u,l⟩|⟨t,l⟩
  · rw [ports,write_feed l,h _ (marked i l) u]
  · rw [ports,write_rail l,h.loop i e (k _) l]

structure Filling (w : Style) (g : Gate) (s : Supply) (R : Dir → Prop)
    (D : Finset Pt) (f : Canvas) : Prop where
  ok : ∀ c, (∀ t, Pin w c t → ¬R (fromSide t)) → (device w g c).ok (ports f c)
  hide : ∀ c ∈ D, ∀ p, (device w g c).live p → ports f c p = 0
  word : ∀ p i, f (rim N p (site w p i)) = s p i

theorem fill (g : Gate) (w : Style) (s : Supply) (R : Dir → Prop)
    (b : (∃ u, words g s u) ∨ ∃ p, R p) (l : D.card ≤ 4) (e : ∀ c ∈ D, Close z c)
    (m : ∀ p, g.live p → ∀ i j, data p i j ∈ mark w D → s p (i,j) = 0) :
    ∃ f, Filling w g s R D f := by
  have o : (mark w D).card < 64 := by have := mark_count w D;omega
  obtain ⟨a,h,y,r,u⟩ := supply b o m
  refine ⟨write w g a (offset w g a z),?_,?_,?_⟩
  · exact fun _ k => write_ok h (fun t p => r t p.1 (k t p)) _
  · exact fun c i _ q => Hidden.output u i (e c i) h q
  · rintro p ⟨i,j⟩
    rw [write_feed (data_wire w p (i,j))]
    exact y p i j


end Gibbs.Circuit
