import Gibbs.Pruning.Hidden

/-! # Fill a clipped parent with an exact exterior and a blank patch -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
namespace Gibbs.Pruning
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}

variable {C : Pt}

lemma Internal.child (a : Internal n w Q g f K)
    (l : Filling w g (prescribed n w T) (Released n w Q) D f)
    (b : ∀ p, Avoids n w D p (T p)) (h : Strands n w g T) (i : Rect 0 N c) :
    ∃ u, Fits (length n) (patch n T K) c u ∧
      Good n (style c) (device w g c) (viewAt (length n) c Q) u ∧ (c ∈ D → u = 0) := by
  by_cases j : c ∈ D
  · exact ⟨0,a.zero l b i j,fun _ _ _ => Gate.blank _,fun _ => rfl⟩
  by_cases o : ∃ s, Pin w c s ∧ Released n w Q (fromSide s)
  · obtain ⟨s,⟨v,rfl⟩,t⟩ := o
    obtain ⟨u,e,k⟩ := a.pin v t T
    exact ⟨u,k,e,fun z => (j z).elim⟩
  have v := l.ok c (fun s r t => o ⟨s,r,t⟩)
  have k := cell_preset h a.send (funext fun p => funext fun d => l.word p d) i v
  obtain ⟨u,e,r⟩ := k.partial (viewAt (length n) c Q)
  exact ⟨u,r,e,fun z => (j z).elim⟩

def Small (D : Finset Pt) :=
  D.card ≤ 4 ∧ (∀ c ∈ D, Rect 0 N c) ∧ ∃ z, ∀ c ∈ D, Close z c

theorem fill_parent (d : Small D) (b : ∀ p, Avoids n w D p (T p))
    (h : Strands n w g T)
    (k : Active n w Q → ∃ m, words g (prescribed n w T) m) :
    ∃ u, Good (n+1) w g Q u ∧ Exact (n+1) T u ∧ Blanked n D u := by
  obtain ⟨z,j⟩ := d.2.2
  obtain ⟨f,l⟩ := Circuit.fill g w (prescribed n w T) (Released n w Q)
    (or_iff_not_imp_right.mpr k) d.1 j (fun p _ => (b p).entries)
  obtain ⟨K,a⟩ := select n w Q g f
  choose! F v e x using fun c (i : Rect 0 N c) => a.child l b h i
  refine ⟨_,build_parent (K := patch n T K) (F := F) (fun _ i => ⟨v _ i,e _ i⟩),
    imposed _ _ _ _,?_⟩
  intro c r y i
  have o := d.2.1 c r
  rw [sewn_ports (v _ o) i,x _ o r]
  rfl

end Gibbs.Pruning
