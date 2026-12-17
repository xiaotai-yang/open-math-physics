import Gibbs.Open3.Relative
import Gibbs.Gauge.Repair

/-! # A joint code for soft pins and plaquette flux

W is the physical grid. V has the same end points and deletes the
vertices on its pinned faces. P also allows dangling pinned edges.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open scoped Classical symmDiff
namespace Gibbs.Open3
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r k : ℕ} {W V U : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y P : Region d} {s t : Bits Λ}

structure Pins (W V : Box d) (I : Finset (Fin d)) (P Λ : Region d) : Prop where
  holds : Holds W Λ
  pins : P ⊆ Λ
  one : ∀ x ∈ P, degree I x = 1
  edge : ∀ i ∈ I, ∀ t, (W i).edge t ↔ (V i).edge t
  relative : ∀ x, isEdge V I x ↔ isEdge W I x ∧ x ∉ P
  sub : ∀ x, Active V x → Active W x

def pinCells (W : Box d) (I : Finset (Fin d)) (P Λ : Region d) :=
  (Λ.filter fun x => Active W x ∧ degree I x = 2) ∪ (Λ ∩ P)

def soft (W : Box d) (I : Finset (Fin d)) (P Λ : Region d) : Code Λ where
  cells := pinCells W I P Λ
  inside := union_subset (filter_subset _ _) inter_subset_left
  read s := ((code W I Λ).read s \ P) ∪
    ((Λ ∩ P).filter fun x => spins s x ≠ 0)
  sub s := by
    apply union_subset_union _ (filter_subset _ _)
    intro x j
    have h := mem_filter.mp (mem_sdiff.mp j).1
    exact mem_filter.mpr ⟨h.1,flux_typed _ _ _ _ h.2⟩
  plus s t := by
    ext x
    rw [(code W I Λ).plus]
    by_cases u : x ∈ P
    · by_cases h : x ∈ Λ
      · simp [mem_symmDiff,u,h,spin_at _ h,val_add,toggle]
      · simp [mem_symmDiff,u,h,Gauge.code]
    · simp [mem_symmDiff,u]

namespace Pins
variable (p : Pins W V I P Λ)
include p

lemma holds_rel : Holds V Λ := fun _ h => p.holds _ (p.sub _ h)

lemma diff_eq (f : Forms.Field d) : Forms.diff W I f = Forms.diff V I f := by
  apply sum_congr rfl
  intro i l
  funext x
  simp only [dir,Line.diff,p.edge i l]

lemma no_pin (h : flux W I s x ≠ 0) : x ∉ P := by
  intro a
  have := p.one _ a
  have := (flux_typed W I s _ h).2
  omega

lemma read : x ∈ (soft W I P Λ).read s ↔
    flux W I s x ≠ 0 ∨ x ∈ P ∧ spins s x ≠ 0 := by
  simp only [soft,mem_union,mem_sdiff,read_flux p.holds,mem_filter,mem_inter]
  exact ⟨fun h => h.imp And.left (fun l => ⟨l.1.2,l.2⟩),
    fun h => h.imp (fun l => ⟨l,p.no_pin l⟩) (fun l => ⟨⟨p.pins l.1,l.1⟩,l.2⟩)⟩

lemma read_pin (a : x ∈ P) :
    x ∈ (soft W I P Λ).read s ↔ spins s x ≠ 0 := by
  rw [p.read]
  exact ⟨fun h => h.elim (fun e => (p.no_pin e a).elim) And.right,
    fun e => Or.inr ⟨a,e⟩⟩

lemma pin_zero (a : x ∈ P) (e : x ∉ (soft W I P Λ).read s) : spins s x = 0 :=
  Classical.byContradiction fun h => e ((p.read_pin a).mpr h)

lemma same_input (h : x ∉ P ∨ spins s x = 0) :
    input W I s x = input V I s x := by
  rcases h with a|a
  · simp [input,limit,p.relative,a]
  simp [input,limit,a]

lemma same_flux (h : ∀ y, Near 1 x y → y ∈ P → spins s y = 0) :
    flux W I s x = flux V I s x := by
  rw [flux,flux,p.diff_eq]
  exact diff_local (fun y l => p.same_input (or_iff_not_imp_left.mpr fun e => h y l (not_not.mp e)))

lemma flat (h : (soft W I P Λ).read s = ∅) :
    (code V I Λ).read s = ∅ ∧ ∀ x ∈ P, spins s x = 0 := by
  have u (x) : x ∉ (soft W I P Λ).read s := by rw [h];simp
  have v : ∀ x ∈ P, spins s x = 0 := fun _ l => p.pin_zero l (u _)
  refine ⟨(flat_iff p.holds_rel).mpr (funext fun x => ?_),v⟩
  rw [← p.same_flux (fun _ _ => v _)]
  exact Classical.byContradiction fun h => u _ (p.read.mpr (Or.inl h))

lemma written (q : Typed V I 1 f) (h : ∀ x ∈ P, spins t x = 0) :
    x ∈ (soft W I P Λ).read (write V I f t) ↔ Forms.diff V I f x ≠ 0 := by
  have y (z) (i : z ∈ P) : spins (write V I f t) z = 0 := by
    rw [spin_at _ (p.pins i),write,if_neg (fun m => (p.relative _ |>.mp m).2 i),
      ← spin_at _ (p.pins i)]
    exact h _ i
  rw [p.read,p.same_flux (fun _ _ => y _),flux_write p.holds_rel q]
  exact or_iff_left (fun m => m.2 (y _ m.1))

lemma copy_flat (q : Typed V I 0 g) (h : ∀ x ∈ X, x ∈ P → spins s x = 0)
    (m : ∀ x ∈ X, isEdge V I x → Forms.diff V I g x = input V I s x) :
    ∃ t, (soft W I P Λ).read t = ∅ ∧ Match X t s ∧ Lives (hood Λ X 2) t := by
  let U (y : Site d) := ∃ x ∈ X, Near 1 x y
  have u := (q.limit U).diff
  let w := maskSpins X s
  have off (y) (i : y ∈ P) : spins w y = 0 := by
    by_cases j : y ∈ X
    · rw [spin_at _ (p.pins i),show w ⟨_,p.pins i⟩ = s ⟨_,p.pins i⟩ from if_pos j,
        ← spin_at _ (p.pins i)]
      exact h _ j i
    rw [spin_at _ (p.pins i),show w ⟨_,p.pins i⟩ = false from if_neg j]
    rfl
  refine ⟨write V I (Forms.diff V I (limit U g)) w,?_,agrees ?_ ?_,living ?_ ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x i
    rw [p.written u off,Forms.square] at i
    exact i rfl
  · exact fun _ j => if_pos j
  · intro x i v
    exact (diff_local (fun _ l => lim_at (P := U) ⟨x,i,l⟩ _)).trans (m x i v)
  · intro x j
    exact if_neg fun z => j (mem_hood.mpr ⟨x.property,_,z,near_self _ _⟩)
  · intro x j
    obtain ⟨_,_,v⟩ := diff_use j
    obtain ⟨_,_,_,a,b⟩ := dir_use v
    obtain ⟨y,i,o⟩ := (lim_use b).1
    exact mem_hood.mpr ⟨p.holds_rel _ (u _ j).1,y,i,o.trans a.symm⟩

lemma ground (v : Retracts V I) : Ground (soft W I P Λ) 6 := by
  intro X _ Y _ a s e
  rw [union_empty] at e
  obtain ⟨h,i⟩ := p.flat e
  obtain ⟨g,q,l⟩ := v.exactness (input_typed V I s) ((flat_iff p.holds_rel).mp h)
  obtain ⟨t,b,m,w⟩ := p.copy_flat (X := Y) q (fun _ _ => i _) (fun x _ _ => congrFun l x)
  exact ⟨t,b,w.avoid (Gluing.disjoint a.symm (by decide)),m⟩

end Pins
end Gibbs.Open3
