import Gibbs.Open3.Pins
import Gibbs.Open3.Representatives

/-! # Removing the listed pins leaves a closed relative flux -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open scoped Classical symmDiff
namespace Gibbs.Open3
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r k : ℕ} {W V U : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y P : Region d} {s t : Bits Λ}

lemma spins_zero (Λ : Region d) (x : Site d) : spins (Parity.zeros Λ) x = 0 := by
  by_cases a : x ∈ Λ
  · rw [spin_at _ a]; rfl
  exact dif_neg a

lemma hood_comp (v : x ∈ hood Λ A a) (w : Near r x y) (j : y ∈ Λ) :
    y ∈ hood Λ A (a+r) := by
  obtain ⟨_,z,t,u⟩ := mem_hood.mp v
  exact mem_hood.mpr ⟨j,z,t,u.trans w⟩

lemma hood_join (i : A ⊆ hood Λ C a) (e : x ∈ hood Λ A r) :
    x ∈ hood Λ C (a+r) := by
  obtain ⟨j,y,u,l⟩ := mem_hood.mp e
  exact hood_comp (i u) l j

namespace Pins
variable (p : Pins W V I P Λ)
include p

lemma read_local (a : Match (hood Λ {x} 1) s t) :
    x ∈ (soft W I P Λ).read s ↔ x ∈ (soft W I P Λ).read t := by
  have w := read_near (I := I) p.holds a
  rw [read_flux p.holds,read_flux p.holds] at w
  rw [p.read,p.read,w]
  by_cases q : x ∈ P
  · have u := p.pins q
    rw [spin_at _ u,spin_at _ u,a _ (mem_hood.mpr ⟨u,x,mem_singleton_self _,near_self _ _⟩)]
  simp [q]

lemma read_lives (b : Lives C s) : (soft W I P Λ).read s ⊆ hood Λ C 1 := by
  intro x i
  have q := (soft W I P Λ).inside ((soft W I P Λ).sub s i)
  by_contra a
  have w : Match (hood Λ {x} 1) s (Parity.zeros Λ) := by
    intro j u
    obtain ⟨_,z,v,o⟩ := mem_hood.mp u
    rw [mem_singleton.mp v] at o
    exact b _ (fun l => a (mem_hood.mpr ⟨q,_,l,o.symm⟩))
  exact notMem_empty x (by simpa using (p.read_local w).mp i)

lemma no_pins (e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C)
    (h : x ∈ hood Λ C 50) (m : x ∈ P) :
    spins (s ⊻ maskSpins C s) x = 0 := by
  have u := p.pins m
  rw [spin_at _ u,at_add,maskSpins]
  by_cases j : x ∈ C
  · simp [j,Gauge.val]
  simp only [if_neg j,Bool.xor_false]
  exact (spin_at _ u).symm.trans (p.pin_zero m fun a => j (e (mem_inter.mpr ⟨a,h⟩)))

lemma no_pins' (e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C)
    (h : x ∈ hood Λ C 3) :
    x ∈ (soft W I P Λ).read (s ⊻ maskSpins C s) ↔
    x ∈ (code V I Λ).read (s ⊻ maskSpins C s) := by
  rw [p.read,read_flux p.holds_rel,p.same_flux (fun _ o m =>
    p.no_pins e (hood_mono (by decide : 3+1 ≤ 50) (hood_comp h o (p.pins m))) m)]
  exact or_iff_left fun m => m.2 (p.no_pins e (hood_mono (by decide : 3 ≤ 50) h) m.1)

lemma masked_read (s : Bits Λ) (C : Region d) :
    (soft W I P Λ).read (maskSpins C s) ⊆ hood Λ C 1 :=
  p.read_lives fun _ i => if_neg i

lemma isolated (e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C) :
    (code V I Λ).read (s ⊻ maskSpins C s) ∩ hood Λ (hood Λ C 1) 2 ⊆ hood Λ C 1 := by
  intro x i
  obtain ⟨j,l⟩ := mem_inter.mp i
  have h : x ∈ hood Λ C 3 := hood_join (a := 1) (r := 2) (Subset.refl _) l
  rw [← p.no_pins' e h,(soft W I P Λ).plus,mem_symmDiff] at j
  rcases j with v|v
  · exact mem_hood.mpr ⟨hood_sub h,x,e (mem_inter.mpr
      ⟨v.1,hood_mono (by decide : 3 ≤ 50) h⟩),near_self _ _⟩
  exact p.masked_read _ _ v.1

lemma restore (e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C)
    (h : (soft W I P Λ).read t =
      (code V I Λ).read (s ⊻ maskSpins C s) ∩ hood Λ C 1) :
    (soft W I P Λ).read (t ⊻ maskSpins C s) = (soft W I P Λ).read s ∩ C := by
  let Z := soft W I P Λ
  let D := hood Λ C 1
  have u : (code V I Λ).read (s ⊻ maskSpins C s) ∩ D =
      Z.read (s ⊻ maskSpins C s) ∩ D := by
    ext x
    by_cases i : x ∈ D
    · rw [mem_inter,mem_inter,← p.no_pins' e (hood_mono (by decide : 1 ≤ 3) i)]
    simp only [mem_inter,i,and_false]
  have r : Z.read s ∩ D = Z.read s ∩ C := by
    apply Subset.antisymm
    · exact fun _ j => mem_inter.mpr ⟨(mem_inter.mp j).1,e (mem_inter.mpr
        ⟨(mem_inter.mp j).1,hood_mono (by decide : 1 ≤ 50) (mem_inter.mp j).2⟩)⟩
    exact fun _ j => mem_inter.mpr ⟨(mem_inter.mp j).1,mem_hood.mpr
      ⟨Z.inside (Z.sub _ (mem_inter.mp j).1),_,(mem_inter.mp j).2,near_self _ _⟩⟩
  have q : ∀ A B : Region d, (A ∆ B) ∩ D = (A ∩ D) ∆ (B ∩ D) :=
    fun _ _ => inf_symmDiff_distrib_right _ _ _
  change Z.read (t ⊻ maskSpins C s) = Z.read s ∩ C
  rw [Z.plus,h,u,Z.plus,q,inter_eq_left.mpr (p.masked_read s C),
    symmDiff_symmDiff_cancel_right,r]

end Pins
end Gibbs.Open3
