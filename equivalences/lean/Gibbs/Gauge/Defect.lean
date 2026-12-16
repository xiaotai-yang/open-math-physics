import Gibbs.Gauge.Cutoff

/-! # An isolated part of a syndrome is closed -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

lemma read_near (p : Holds W Λ) (a : Match (hood Λ {x} 1) s t) :
    x ∈ (code W I Λ).read s ↔ x ∈ (code W I Λ).read t := by
  rw [read_flux p,read_flux p,flux,flux]
  have z : ∀ y, Near 1 x y → input W I s y = input W I t y := by
    intro y j
    by_cases h : isEdge W I y
    · have b := p _ h.1
      have q : y ∈ hood Λ {x} 1 := mem_hood.mpr ⟨b,x,mem_singleton_self _,j⟩
      rw [input,input,lim_at h,lim_at h,spin_at _ b,spin_at _ b,a ⟨y,b⟩ q]
    · rw [input,input,lim_off h,lim_off h]
  rw [diff_local (W := W) (I := I) z]

lemma closed (p : Holds W Λ) (b : 2 ≤ r)
    (e : (code W I Λ).read s ∩ hood Λ C r ⊆ C) :
    Forms.diff W I (limit (· ∈ C) (flux W I s)) = 0 := by
  funext x
  by_contra h
  obtain ⟨_,_,v⟩ := diff_use (show Forms.diff W I (limit (· ∈ C) (flux W I s)) x ≠ 0 from h)
  obtain ⟨_,y,_,j,t⟩ := dir_use v
  have u := (lim_use t).1
  have l : ∀ z, Near 1 x z → limit (· ∈ C) (flux W I s) z = flux W I s z := by
    intro z k
    by_cases i : z ∈ C
    · exact lim_at i _
    rw [lim_off i]
    symm
    by_contra n
    have m := (read_flux p).mpr n
    exact i (e (mem_inter.mpr ⟨m,mem_hood.mpr
      ⟨(code W I Λ).inside ((code W I Λ).sub _ m),_,u,(j.symm.trans k).mono b⟩⟩))
  exact h ((diff_local l).trans (congrFun (Forms.square W I (input W I s)) x))

lemma defect (p : Holds W Λ) (l : I.card = 3) (q : Long W I z (a+I.card))
    (h : z ∈ C) (d : Small C a) (o : 2 ≤ r)
    (e : (code W I Λ).read s ∩ hood Λ C r ⊆ C) :
    ∃ t, (code W I Λ).read t = (code W I Λ).read s ∩ C ∧ Lives (hood Λ C (a+3)) t := by
  have k := (flux_typed W I s).limit (· ∈ C)
  obtain ⟨g,u,v,w⟩ := Forms.compact q (by omega) k (closed p o e)
    (fun _ j => d _ h _ (lim_use j).1)
  refine ⟨write W I g (Parity.zeros _),?_,living (fun _ _ => rfl) ?_⟩
  · ext x
    rw [mem_inter,read_flux p,read_flux p,flux_write p u,w]
    by_cases j : x ∈ C <;> simp [limit,j]
  · rw [← l]
    exact fun x i => mem_hood.mpr ⟨p _ (u _ i).1,z,h,v _ i⟩


end Gibbs.Gauge
