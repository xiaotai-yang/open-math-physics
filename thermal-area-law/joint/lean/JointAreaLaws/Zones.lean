import JointAreaLaws.Slabs
import JointAreaLaws.Subadditivity
import JointAreaLaws.Paths
import JointAreaLaws.Restore

/-!
Physical tensor labels for a possibly irregular layer. Level 0 is the left
exterior, levels 1 to k are slabs, and k+1 is the right exterior.
-/
noncomputable section
namespace JointAreaLaws.Box
open Matrix Gibbs CkgGap Finset

variable {D d k : ℕ} {Λ : Box D d}

structure Zones (Λ : Box D d) (k : ℕ) where
  level : Λ.Point → ℕ
  upper : ∀ i, level i ≤ k+1

namespace Zones
variable (Z : Λ.Zones k)

def zone (r : ℕ) : Λ.Region := univ.filter fun i => Z.level i = r
abbrev L := Z.zone 0
abbrev R := Z.zone (k+1)
abbrev M (i : Fin k) := Z.zone (i.val+1)
abbrev slabs := fun i : Fin k => Λ.Basis (Z.M i)
abbrev Grid := Space (Λ.Basis Z.L) (Λ.Basis Z.R) Z.slabs

@[simp] theorem mem {r : ℕ} {i : Λ.Point} : i ∈ Z.zone r ↔ Z.level i = r := by simp [zone]

theorem inside (i : Λ.Point) (hl : i ∉ Z.L) (hr : i ∉ Z.R) : 0 < Z.level i ∧ Z.level i ≤ k := by
  have e := Z.upper i
  simp only [L,R,mem] at hl hr
  omega

def slabAt (i : Λ.Point) (hl : i ∉ Z.L) (hr : i ∉ Z.R) : Fin k :=
  ⟨Z.level i - 1,by have := Z.inside i hl hr; omega⟩

theorem slab_mem (i : Λ.Point) (hl : i ∉ Z.L) (hr : i ∉ Z.R) :
    i ∈ Z.M (Z.slabAt i hl hr) := by
  rw [M,mem,slabAt]
  have := Z.inside i hl hr
  simp only
  omega

def assemble (a : Z.Grid) : Λ.Config := fun i =>
  if hl : i ∈ Z.L then a.1.1 ⟨i,hl⟩
  else if hr : i ∈ Z.R then a.1.2 ⟨i,hr⟩
  else a.2 (Z.slabAt i hl hr) ⟨i,Z.slab_mem i hl hr⟩

def read (x : Λ.Config) : Z.Grid :=
  ((fun i => x i.val, fun i => x i.val),fun _ i => x i.val)

theorem read_assemble (a : Z.Grid) : Z.read (Z.assemble a) = a := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    exact dif_pos i.property
  · funext i
    have h : i.val ∉ Z.L := by
      have e := Z.mem.mp i.property
      rw [L,mem]; omega
    change Z.assemble a i.val = _
    rw [assemble,dif_neg h,dif_pos i.property]
  · funext r i
    have e : Z.level i.val = r.val + 1 := Z.mem.mp i.property
    have hl : i.val ∉ Z.L := by rw [L,mem]; omega
    have hr : i.val ∉ Z.R := by rw [R,mem]; omega
    have eq : Z.slabAt i.val hl hr = r := Fin.ext (by simp [slabAt,e])
    change Z.assemble a i.val = a.2 r i
    rw [assemble,dif_neg hl,dif_neg hr]
    exact (show ∀ (s : Fin k) (hs : i.val ∈ Z.M s), s = r → a.2 s ⟨i.val,hs⟩ = a.2 r i
      from fun s _ h => by subst s; rfl) _ _ eq

def pack : Z.Grid ≃ Λ.Config where
  toFun := Z.assemble
  invFun := Z.read
  left_inv := Z.read_assemble
  right_inv x := by
    funext i
    simp [assemble,read]

theorem pack_L (a : Z.Grid) (i : ↥Z.L) : Z.pack a i.val = a.1.1 i :=
  congrFun (congrArg (fun t => t.1.1) (Z.read_assemble a)) i

theorem pack_R (a : Z.Grid) (i : ↥Z.R) : Z.pack a i.val = a.1.2 i :=
  congrFun (congrArg (fun t => t.1.2) (Z.read_assemble a)) i

theorem pack_M (a : Z.Grid) (r : Fin k) (i : ↥(Z.M r)) : Z.pack a i.val = a.2 r i :=
  congrFun (congrArg (fun t => t.2 r) (Z.read_assemble a)) i

theorem cover (i : Λ.Point) : i ∈ Z.L ∨ i ∈ Z.R ∨ ∃ r, i ∈ Z.M r := by
  by_cases hl : i ∈ Z.L
  · exact Or.inl hl
  by_cases hr : i ∈ Z.R
  · exact Or.inr (Or.inl hr)
  exact Or.inr (Or.inr ⟨_,Z.slab_mem i hl hr⟩)

theorem forall_zone (p : ∀ i : Λ.Point, Fin (Λ.spin i + 1) → Fin (Λ.spin i + 1) → Prop)
    (a b : Z.Grid) :
    (∀ i, p i (Z.pack a i) (Z.pack b i)) ↔
      (∀ i : ↥Z.L, p i.val (a.1.1 i) (b.1.1 i)) ∧
      (∀ i : ↥Z.R, p i.val (a.1.2 i) (b.1.2 i)) ∧
      (∀ r, ∀ i : ↥(Z.M r), p i.val (a.2 r i) (b.2 r i)) := by
  constructor
  · intro h
    exact ⟨fun i => by rw [← Z.pack_L,← Z.pack_L b]; exact h _,
      fun i => by rw [← Z.pack_R,← Z.pack_R b]; exact h _,
      fun r i => by rw [← Z.pack_M,← Z.pack_M b]; exact h _⟩
  · rintro ⟨hl,hr,hm⟩ i
    rcases Z.cover i with hi|hi|⟨r,hi⟩
    · rw [Z.pack_L a ⟨i,hi⟩,Z.pack_L b ⟨i,hi⟩]; exact hl ⟨i,hi⟩
    · rw [Z.pack_R a ⟨i,hi⟩,Z.pack_R b ⟨i,hi⟩]; exact hr ⟨i,hi⟩
    · rw [Z.pack_M a r ⟨i,hi⟩,Z.pack_M b r ⟨i,hi⟩]; exact hm r ⟨i,hi⟩

end Zones

def within {S Z : Λ.Region} (h : Z ⊆ S) (x : Λ.Basis S) : Λ.Basis Z :=
  fun i => x ⟨i.val,h i.property⟩

def halves (U A : Λ.Region) :
    Λ.Basis (A ∩ U) × Λ.Basis (A \ U) ≃ Λ.Basis A :=
  Λ.partition (by ext; simp; tauto) (disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp k).2 (mem_inter.mp h).2)

theorem halves_fst (U A : Λ.Region) (x : Λ.Basis (A ∩ U)) (y : Λ.Basis (A \ U))
    (i : ↥(A ∩ U)) : Λ.halves U A (x,y) ⟨i.val,(mem_inter.mp i.property).1⟩ = x i :=
  dif_pos i.property

theorem halves_snd (U A : Λ.Region) (x : Λ.Basis (A ∩ U)) (y : Λ.Basis (A \ U))
    (i : ↥(A \ U)) : Λ.halves U A (x,y) ⟨i.val,(mem_sdiff.mp i.property).1⟩ = y i :=
  dif_neg fun h => (mem_sdiff.mp i.property).2 (mem_inter.mp h).2

theorem basis_card (A : Λ.Region) : Fintype.card (Λ.Basis A) ≤ d ^ A.card := by
  unfold Basis
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (prod_le_prod' (fun i _ => Λ.bound i.val)).trans_eq (by simp)

end JointAreaLaws.Box
