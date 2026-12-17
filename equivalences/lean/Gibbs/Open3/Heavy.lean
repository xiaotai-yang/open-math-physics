import Gibbs.Open3.Representatives
import Gibbs.Polymer.Geometry

/-! # The exact decomposition of a syndrome by its large components -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d R c n : ℕ} {Λ C D F G P X : Region d}
  {U V : Finset (Region d)} {Z : Code Λ} {s t : Bits Λ} {x : Site d}

def Complete (Z : Code Λ) (R c : ℕ) :=
  ∀ s, ∀ C ∈ parts (grid id R) (Z.read s), Realized Z c C

def Heavy (n : ℕ) (D C : Region d) := ¬(C.card ≤ n ∧ C ⊆ D)

def large (Z : Code Λ) (R c n : ℕ) (D : Region d) :=
  (chunks (grid id R) Z.cells).filter (fun C => Heavy n D C ∧ Realized Z c C)

def heavyPart (R n : ℕ) (D F : Region d) :=
  chooseParts (grid id R) (Heavy n D) F

def remainder (R n : ℕ) (D F : Region d) :=
  flat (chooseParts (grid id R) (fun C => ¬ Heavy n D C) F)

def allowed (Λ D : Region d) (R : ℕ) (U : Finset (Region d)) :=
  D \ hood Λ (flat U) R

lemma large_sub (h : U ⊆ large Z R c n D) : U ⊆ chunks (grid id R) Z.cells :=
  h.trans (filter_subset ..)

lemma large_real (h : U ⊆ large Z R c n D) : ∀ C ∈ U, Realized Z c C :=
  fun _ i => (mem_filter.mp (h i)).2.2

lemma large_heavy (h : U ⊆ large Z R c n D) : ∀ C ∈ U, Heavy n D C :=
  fun _ i => (mem_filter.mp (h i)).2.1

lemma large_shift (h : U ⊆ large Z R c n D) (j : Packed (grid id R) U) :
    Z.read (shift Z c U) = flat U := shift_read (large_real h) j

lemma Complete.sub (h : Complete Z R c) (s : Bits Λ) (D : Region d) (n : ℕ) :
    heavyPart R n D (Z.read s) ⊆ large Z R c n D := by
  intro C i
  obtain ⟨a,b⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨parts_sub (Z.sub s) a,b,h _ _ a⟩

lemma heavy_packed (R n : ℕ) (D F : Region d) :
    Packed (grid id R) (heavyPart R n D F) :=
  (packed _ _).shrink (filter_subset ..)

lemma large_eq (R n : ℕ) (D F : Region d) :
    remainder R n D F ∪ flat (heavyPart R n D F) = F := by
  rw [union_comm]
  exact partition_parts _ _ _

lemma remainder_sub (R n : ℕ) (D F : Region d) : remainder R n D F ⊆ F := by
  exact subset_union_left.trans (large_eq R n D F).le

lemma remain_allowed (Λ : Region d) (R n : ℕ) (D F : Region d) :
    remainder R n D F ⊆ allowed Λ D R (heavyPart R n D F) := by
  intro x i
  obtain ⟨C,a,b⟩ := mem_flat.mp i
  have g : ¬ Heavy n D C := (show C ∈ parts (grid id R) F ∧ ¬ Heavy n D C by simpa only [chooseParts,mem_filter] using a).2
  refine mem_sdiff.mpr ⟨(not_not.mp g).2 b,?_⟩
  intro e
  obtain ⟨_,y,j,k⟩ := mem_hood.mp e
  exact separated_parts (grid id R) (Heavy n D) F _ j _ i k

lemma Complete.light (h : Complete Z R c) (s : Bits Λ) (D : Region d) (n : ℕ) :
    Light Z (grid id R) c n (remainder R n D (Z.read s)) := by
  let Q := chooseParts (grid id R) (fun C => ¬ Heavy n D C) (Z.read s)
  have i : Q ⊆ parts (grid id R) (Z.read s) := by intro C j; simp only [Q,chooseParts,mem_filter] at j; exact j.1
  refine (Every.flat (i.trans (parts_sub (Subset.refl _))) ((packed _ _).shrink i)).mpr ?_
  intro C j
  have g : ¬ Heavy n D C := (show C ∈ parts (grid id R) (Z.read s) ∧ ¬ Heavy n D C by simpa only [Q,chooseParts,mem_filter] using j).2
  exact ⟨(not_not.mp g).1,h _ _ (i j)⟩

lemma allowed_remote (i : F ⊆ allowed Λ D R U) (j : F ⊆ Λ) :
    Remote (grid id R) (flat U) F :=
  fun x u _ v k => (mem_sdiff.mp (i v)).2 (mem_hood.mpr ⟨j v,x,u,k⟩)

lemma heavy_join (h : U ⊆ large Z R c n D) (q : Packed (grid id R) U)
    (i : F ⊆ allowed Λ D R U) (j : F ⊆ Λ) (k : Light Z (grid id R) c n F) :
    heavyPart R n D (F ∪ flat U) = U ∧ remainder R n D (F ∪ flat U) = F := by
  have a (C) (t : C ∈ parts (grid id R) F) : ¬Heavy n D C :=
    not_not.mpr ⟨(k C t).1,(mem_parts.mp t).1.trans (i.trans sdiff_subset)⟩
  unfold heavyPart remainder chooseParts
  rw [remote_parts (allowed_remote i j).symm,q.parts_flat (large_sub h)]
  constructor
  · ext C
    simp only [mem_filter,mem_union]
    exact ⟨fun ⟨v,b⟩ => v.resolve_left (fun t => a _ t b),fun v => ⟨.inr v,large_heavy h _ v⟩⟩
  refine Eq.trans (congrArg flat ?_) (flat_parts (grid id R) F)
  ext C
  simp only [mem_filter,mem_union]
  exact ⟨fun ⟨v,b⟩ => v.resolve_right (fun t => b (large_heavy h _ t)),fun v => ⟨.inl v,a _ v⟩⟩

lemma large_translate (h : U ⊆ large Z R c n D) (q : Packed (grid id R) U)
    (i : F ⊆ allowed Λ D R U) (j : F ⊆ Λ) (s : Bits Λ) :
    Z.read (s ⊻ shift Z c U) = F ∪ flat U ↔ Z.read s = F := by
  have a := (allowed_remote i j).disjoint.symm
  rw [Z.plus,large_shift h q,← add_parts a]
  exact ⟨fun e => by simpa using congrArg (· ∆ flat U) e,fun e => by rw [e]⟩

end Gibbs.Open3
