import Magnets.Chart.Borders

/-! # Available contacts between horizontal and vertical input spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {p q : Offset} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable [Nonempty Λ] {i j : Λ}

variable {F : Λ → Finset Λ}

variable {G : Λ → Λ → Prop} {J : Λ → Finset Λ} {c : Cells Λ (box 2 n)}

structure Links (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) (G : Λ → Λ → Prop) : Prop where
  reverse : ∀ i j, G i j → G j i
  on : ∀ t ∈ tiles n, G (device Λ a t west) (device Λ a t south)
  across : ∀ t ∈ tiles n, step t 0 ∈ tiles n →
    G (device Λ a t west) (device Λ a (step t 0) west)
  up : ∀ t ∈ tiles n, step t 1 ∈ tiles n →
    G (device Λ a t south) (device Λ a (step t 1) south)

def traceGraph (Λ : Region 2) [Nonempty Λ] (a : Site 2) (n : ℕ) (F J : Λ → Finset Λ) :=
  middle (roots (tiles n) (device Λ a)) J (netgraph Λ a n F)

lemma trace_link (f : Fits Λ a n)
    (e : ∀ t ∈ tiles n, ∀ b, J (device Λ a t (b,0)) = traceSet (device Λ a t) b)
    (h : t ∈ tiles n) (k : u ∈ tiles n) (d : t ≠ u ∨ b ≠ b')
    {x y : Fin 4} (l : x ≠ 3) (r : y ≠ 3)
    (p : netgraph Λ a n F (device Λ a t (b,x)) (device Λ a u (b',y))) :
    traceGraph Λ a n F J (device Λ a t (b,0)) (device Λ a u (b',0)) := by
  refine ⟨input h b,input k b',fun v => ?_,?_⟩
  · have g := f.device_unique h k v
    exact d.elim (fun z => z g.1) (fun z => z (Prod.mk.inj g.2).1)
  rw [allows,e _ h,e _ k]
  exact ⟨_,trace_iff.mpr ⟨x,l,rfl⟩,_,trace_iff.mpr ⟨y,r,rfl⟩,p⟩

lemma links (f : Fits Λ a n) (m : Marked Λ a n F)
    (w : Weave c (tiles n) (device Λ a) 1) :
    ∃ G, Respects (roots (tiles n) (device Λ a)) G ∧
      Covers (tiles n) (device Λ a) G (netgraph Λ a n F) ∧ Links Λ a n G := by
  obtain ⟨J,j⟩ := w.label (run (device Λ a))
  have e : ∀ t ∈ tiles n, ∀ b, J (device Λ a t (b,0)) = traceSet (device Λ a t) b := j
  refine ⟨traceGraph Λ a n F J,middle_edges,?_,?_⟩
  · intro t h u k b b' g
    rw [←e _ h,←e _ k]
    exact g.2.2.2
  constructor
  · rintro i j ⟨h,k,p,a,s,b,t,u⟩
    exact ⟨k,h,p.symm,b,t,a,s,flip u⟩
  · exact fun t h => trace_link f e h h (b:=false) (b':=true) (Or.inr (by decide))
      (x:=0) (y:=0) (by decide) (by decide) (m.diagram f h).ws
  · exact fun t h k => trace_link f e h k (b:=false) (b':=false) (Or.inl (step_ne _ _))
      (x:=2) (y:=0) (by decide) (by decide) (m.horizontal f h k)
  exact fun t h k => trace_link f e h k (b:=true) (b':=true) (Or.inl (step_ne _ _))
    (x:=2) (y:=0) (by decide) (by decide) (m.vertical f h k)

end Chart
end Tile
end Chiral
end Magnets
