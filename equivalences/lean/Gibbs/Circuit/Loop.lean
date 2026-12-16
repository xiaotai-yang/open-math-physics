import Gibbs.Circuit.Locality

/-! # Propagation around the three passive sides of a test loop -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

lemma along {α : Type} (v : ℤ → α) {m n : ℤ} (a : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → v i = v (i+1)) : v m = v n := by
  suffices t : ∀ j, m ≤ j → j ≤ n → v m = v j from t _ a le_rfl
  intro j u
  induction j,u using Int.le_induction with
  | base => exact fun _ => rfl
  | succ i o ih =>
    intro e
    exact (ih (by omega)).trans (h i o (by omega))

def Sound (w : Style) (g : Gate) (f : Canvas) (t : Test) :=
  ∀ x y, col t ≤ x → x ≤ col t+4 → 25*B ≤ y → y ≤ 75*B →
    (device w g (x,y)).ok (ports f (x,y))

lemma Sound.equal (v : Sound w g f t) (n : p ≠ q)
    (l : Rail t (tap c p)) (r : Rail t (tap c q)) (h : ¬Main t c) :
    f (tap c p) = f (tap c q) := by
  obtain ⟨i,j,u,o⟩ := l.window
  have z := update (v c.1 c.2 i j u o) n l r
  rw [idle h] at z
  exact eq_of_double z

lemma Sound.bar (v : Sound w g f t) (h : y = 25*B ∨ y = 75*B) :
    f (false,y,col t+1) = f (false,y,col t+4) := by
  refine along (fun x => f (false,y,x)) (by omega) ?_
  intro x l r
  suffices e : f (tap (x,y) west) = f (tap (x,y) east) by simpa only [left,right] using e
  apply v.equal (c := (x,y)) (p := west) (q := east) (by decide)
  · rw [left,loop_h]
    exact ⟨h,by dsimp;omega,by dsimp;omega⟩
  · rw [right,loop_h]
    exact ⟨h,by dsimp;omega,by dsimp;omega⟩
  · unfold Main; dsimp only;omega

lemma Sound.back (v : Sound w g f t) :
    f (true,col t+4,25*B+1) = f (true,col t+4,75*B) := by
  have := plenty
  refine along (fun y => f (true,col t+4,y)) (by omega) ?_
  intro y l r
  suffices e : f (tap (col t+4,y) south) = f (tap (col t+4,y) north) by
    simpa only [down,high] using e
  apply v.equal (c := (col t+4,y)) (p := south) (q := north) (by decide)
  · rw [down,loop_v]
    exact ⟨Or.inr rfl,l,r.le⟩
  · rw [high,loop_v]
    exact ⟨Or.inr rfl,by dsimp;omega,by dsimp;omega⟩
  · unfold Main;dsimp only;omega


end Gibbs.Circuit
