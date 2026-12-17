import Gibbs.Open3.Heavy

/-! # Partitioning the spin sum without multiplicity errors -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d R c n : ℕ} {Λ C D F G P X : Region d}
  {U V : Finset (Region d)} {Z : Code Λ} {s t : Bits Λ} {x : Site d}

def sectionAt (Z : Code Λ) (R n : ℕ) (D : Region d)
    (U : Finset (Region d)) (F : Region d) :=
  (univ.filter (fun s => heavyPart R n D (Z.read s) = U)).filter
    (fun s => remainder R n D (Z.read s) = F)

lemma section_iff : s ∈ sectionAt Z R n D U F ↔
    heavyPart R n D (Z.read s) = U ∧ remainder R n D (Z.read s) = F := by
  simp [sectionAt]

lemma section_good (h : Complete Z R c) (i : s ∈ sectionAt Z R n D U F) :
    Packed (grid id R) U ∧ F ⊆ allowed Λ D R U ∧ Light Z (grid id R) c n F := by
  obtain ⟨rfl,rfl⟩ := section_iff.mp i
  exact ⟨heavy_packed R n D _,remain_allowed Λ R n D _,h.light s D n⟩

lemma section_read (i : s ∈ sectionAt Z R n D U F) : Z.read s = F ∪ flat U := by
  obtain ⟨rfl,rfl⟩ := section_iff.mp i
  exact (large_eq ..).symm

lemma section_shift (h : U ⊆ large Z R c n D) (q : Packed (grid id R) U)
    (i : F ⊆ allowed Λ D R U) (j : F ⊆ Λ) (k : Light Z (grid id R) c n F) (s : Bits Λ) :
    s ⊻ shift Z c U ∈ sectionAt Z R n D U F ↔ s ∈ fiber Z F := by
  rw [in_fiber,← large_translate h q i j s]
  refine ⟨section_read,fun e => section_iff.mpr ?_⟩
  rw [e]
  exact heavy_join h q i j k

variable {β : Type*} [AddCommMonoid β]

lemma section_sum (h : Complete Z R c) (i : U ⊆ large Z R c n D) (j : F ⊆ Λ)
    (w : Bits Λ → β) :
    ∑ s ∈ sectionAt Z R n D U F, w s =
      if Packed (grid id R) U ∧ F ⊆ allowed Λ D R U ∧ Light Z (grid id R) c n F
      then ∑ s ∈ fiber Z F, w (s ⊻ shift Z c U) else 0 := by
  split
  next k =>
    have b := section_shift i k.1 k.2.1 j k.2.2
    symm
    exact sum_bij' (fun s _ => s ⊻ shift Z c U) (fun s _ => s ⊻ shift Z c U)
      (fun s a => (b s).mpr a) (fun s a => (b _).mp (by rwa [invol]))
      (fun _ _ => invol ..) (fun _ _ => invol ..) (fun _ _ => rfl)
  next k =>
    exact sum_eq_zero fun _ t => (k (section_good h t)).elim

theorem light_sum (h : Complete Z R c) (i : Disjoint Z.cells P)
    (D : Region d) (n : ℕ) (w : Bits Λ → β) :
    ∑ s, w s =
    ∑ U ∈ (large Z R c n D).powerset, ∑ F ∈ (Λ \ P).powerset,
      if Packed (grid id R) U ∧ F ⊆ allowed Λ D R U ∧ Light Z (grid id R) c n F
      then ∑ s ∈ fiber Z F, w (s ⊻ shift Z c U) else 0 := by
  have k (s : Bits Λ) : remainder R n D (Z.read s) ⊆ Λ \ P := by
    intro x a
    have b := Z.sub s (remainder_sub R n D _ a)
    exact mem_sdiff.mpr ⟨Z.inside b,disjoint_left.mp i b⟩
  rw [← sum_fiberwise_of_maps_to (g := fun s => heavyPart R n D (Z.read s))
    (t := (large Z R c n D).powerset) (fun s _ => mem_powerset.mpr (h.sub s D n))]
  refine sum_congr rfl fun U a => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun s => remainder R n D (Z.read s))
    (t := (Λ \ P).powerset) (fun s _ => mem_powerset.mpr (k s))]
  exact sum_congr rfl fun _ b => section_sum h (mem_powerset.mp a)
    ((mem_powerset.mp b).trans sdiff_subset) w

end Gibbs.Open3
