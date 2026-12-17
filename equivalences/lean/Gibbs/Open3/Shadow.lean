import Gibbs.Open3.Patch

/-! # The data read by a conditional small-gas weight -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

def shadow (Λ C : Region d) := hood Λ C (120*C.card+52)
def Misses (Λ X : Region d) (V : ListOf d) :=
  ∀ C ∈ V, Disjoint X (shadow Λ C)

lemma Misses.shrink (h : Misses Λ X V) (i : Y ⊆ X) (j : U ⊆ V) :
    Misses Λ Y U := fun _ a => (h _ (j a)).mono_left i

lemma Misses.clear (h : Misses Λ X V) (i : X ⊆ Λ) :
    ∀ x ∈ X, ∀ y ∈ flat V, ¬Near 50 x y := by
  intro x a y b k
  obtain ⟨C,e,t⟩ := mem_flat.mp b
  exact disjoint_left.mp (h C e) a (mem_hood.mpr
    ⟨i a,y,t,k.symm.mono (by omega)⟩)

lemma Misses.zero (h : Misses Λ X V) (i : X ⊆ Λ) (j : ∀ C ∈ V, Realized Z 120 C) :
    Match (hood Λ X 2) (shift Z 120 V) (zeros Λ) := by
  apply Lives.avoid (X := Λ \ hood Λ X 2) _ (disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 j)
  refine shift_lives j ?_
  intro C a y b
  obtain ⟨t,z,e,f⟩ := mem_hood.mp b
  refine mem_sdiff.mpr ⟨t,fun p => ?_⟩
  obtain ⟨_,x,u,l⟩ := mem_hood.mp p
  exact disjoint_left.mp (h C a) u (mem_hood.mpr
    ⟨i u,z,e,(f.trans l.symm).mono (by omega)⟩)

namespace Bath
variable {H : Bath Λ}

lemma free_join (h : Misses Λ X V) (i : X ⊆ Λ) (a : x ∈ X) :
    x ∈ H.free (U ∪ V) ↔ x ∈ H.free U := by
  rw [free,free,allowed,allowed,flat_join,mem_sdiff,mem_sdiff]
  refine and_congr_right fun _ => not_congr ?_
  simp only [mem_hood]
  exact and_congr_right fun _ =>
    ⟨fun ⟨y,e,t⟩ => ⟨y,(mem_union.mp e).resolve_right fun r => h.clear i _ a _ r t.symm,t⟩,
      fun ⟨y,e,t⟩ => ⟨y,mem_union_left _ e,t⟩⟩

lemma bits_join (h : Misses Λ X V) (i : X ⊆ Λ) (j : V ⊆ H.objects) :
    Match (hood Λ X 2) (H.bits (U ∪ V)) (H.bits U) := by
  have l : V \ U ⊆ V := sdiff_subset
  have p : Disjoint U (V \ U) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have k := (h.shrink (Subset.refl X) l).zero i (large_real (l.trans j))
  have m : U ∪ V = U ∪ (V \ U) := by ext; simp only [mem_union,mem_sdiff];tauto
  rw [bits,bits,m,shift_join _ _ p]
  apply Match.pair _ (fun _ _ => rfl)
  intro x a
  simp [k x a]

lemma kernel_join (h : Misses Λ Ω V) (f : Ω ⊆ Λ) (j : V ⊆ H.objects)
    (l : Profile.Local M Λ X 2) (a : X ⊆ Ω) (b : A ⊆ flags Ω) (U : ListOf d) :
    H.kernel M (U ∪ V) A = H.kernel M U A := by
  rw [kernel_patch,kernel_patch,
    patch_fee (fun _ t => free_join (H := H) (U := U) h f (flags_in b t))
      (fun _ _ => rfl)]
  apply patch_match (b.trans (flags_mono f)) l
  exact (bits_join h f j).shrink (union_subset (fun _ i => by
    obtain ⟨k,y,t,e⟩ := mem_hood.mp i
    exact mem_hood.mpr ⟨k,y,flags_in b t,e⟩) (a.trans (sub_hood f)))

lemma exterior (i : A ⊆ flags Λ) (h : Avoids loc 50 480 A (Λ \ Ω)) :
    A ⊆ flags Ω := by
  apply flags_iff.mpr
  intro x j
  by_contra e
  exact miss h (by decide) _ (mem_sdiff.mpr ⟨flags_in i j,e⟩) _ j (near_self _ _)

end Bath
end Gibbs.Open3
