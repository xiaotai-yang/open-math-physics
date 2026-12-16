import Gibbs.Layer.Reorder

/-! # Every allowed exterior on the large cube induces an allowed original exterior -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma buffer (h : Copy H K φ) (U : Region n) (r : ℕ) :
    (hood H.sites (source H φ U) r).map φ ⊆ hood K.sites U r := by
  intro z t
  obtain ⟨y,f,rfl⟩ := mem_map.mp t
  obtain ⟨i,x,g,w⟩ := mem_hood.mp f
  exact mem_hood.mpr ⟨h.incl (mem_map_of_mem φ i),φ x,(in_source.mp g).2,h.metric.mp w⟩

def shrink (h : Copy H K φ) (E : Exterior K.sites (hood K.sites U r)) :
    Exterior H.sites (hood H.sites (source H φ U) r) where
  m := count (Bits (rest H K φ) × Bath E.m)
  V := renameOp (rotate (order h.incl) (Bath E.m)).symm E.V
  herm := embed_hermitian _ E.herm
  off := by
    intro i A
    let p := rotate (order h.incl) (Bath E.m)
    have b := E.off.mono (buffer h U r) hood_sub
      ((map_subset_map.mpr i).trans h.incl) (renameOp (bits φ _) A)
    have w : Commute E.V (leftOp K.Space (Bath E.m) (put h.incl (localOp i A))) := by
      rw [local_put]
      exact b
    rw [←regroup] at w
    have l := w.map (renameOp p.symm)
    rw [Replica.rename_back] at l
    exact l


end Gibbs.Layer
