import Gibbs.Gauge.Realize

/-! # Copy a locally exact field by a flat field in a two-step collar -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

def maskSpins (X : Region d) (s : Bits Λ) : Bits Λ :=
  fun x => if x.val ∈ X then s x else false

lemma cutoff (p : Holds W Λ) (q : Typed W I 0 g)
    (m : ∀ x ∈ X, isEdge W I x → Forms.diff W I g x = input W I s x) :
    ∃ t, (code W I Λ).read t = ∅ ∧ Match X t s ∧ Lives (hood Λ X 2) t := by
  let P (y : Site d) := ∃ x ∈ X, Near 1 x y
  have t := (q.limit P).diff
  let w := maskSpins X s
  refine ⟨write W I (Forms.diff W I (limit P g)) w,(flat_iff p).mpr ?_,agrees ?_ ?_,living ?_ ?_⟩
  · rw [flux_write p t,Forms.square]
  · exact fun _ j => if_pos j
  · intro x u v
    exact (diff_local (fun _ h => lim_at (P := P) ⟨x,u,h⟩ _)).trans (m x u v)
  · intro x j
    exact if_neg fun z => j (mem_hood.mpr ⟨x.property,_,z,near_self _ _⟩)
  · intro x j
    obtain ⟨_,_,v⟩ := diff_use j
    obtain ⟨_,_,_,a,b⟩ := dir_use v
    obtain ⟨y,i,o⟩ := (lim_use b).1
    exact mem_hood.mpr ⟨p _ (t _ j).1,y,i,o.trans a.symm⟩

lemma ground (p : Holds W Λ) (v : Single W I) : Ground (code W I Λ) 6 := by
  intro X _ Y _ a s e
  rw [union_empty] at e
  obtain ⟨g,q,l⟩ := exactness v (input_typed W I s) ((flat_iff p).mp e)
  obtain ⟨t,h,m,b⟩ := cutoff (X := Y) p q (fun x _ _ => congrFun l x)
  exact ⟨t,h,b.avoid (Gluing.disjoint a.symm (by decide)),m⟩


end Gibbs.Gauge
