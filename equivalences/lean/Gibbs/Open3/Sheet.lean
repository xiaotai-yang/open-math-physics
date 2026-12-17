import Gibbs.Open3.Period
import Gibbs.Open3.Relaxed

/-! # A horizontal sheet flip and its observable syndrome -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}
open Gibbs.Parity hiding add_zero zero_add add_self
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine

lemma has_dir {I : Finset (Fin d)} (w : degree I x = 1) : ∃ i ∈ I, x i % 2 = 1 := by
  obtain ⟨i,j⟩ := card_pos.mp (show 0 < (I.filter (fun i => x i % 2 = 1)).card from
    by change 0 < degree I x;omega)
  exact ⟨i,mem_filter.mp j⟩

lemma end_degree {I : Finset (Fin d)} (w : degree I x = 1) (a : i ∈ I)
    (o : x i % 2 = 1) (l : t % 2 = 0) : degree I (update x i t) = 0 := by
  rw [degree_at a,if_pos o] at w
  rw [degree_update a,if_neg (by omega)]
  omega

namespace Slab
variable (S : Slab d) {E : Region d}

def step (t : ℤ) : Forms.Field d := limit (fun x => Active S.grid x ∧ degree S.dirs x = 0)
  (fun x => if t < x S.F.k then 1 else 0)

def sheet (t : ℤ) : Bits S.sites :=
  write S.grid S.dirs (Forms.diff S.grid S.dirs (S.step t)) (Parity.zeros _)

lemma step_typed : Typed S.grid S.dirs 0 (S.step t) :=
  fun _ j => (lim_use j).1

lemma step_at (t : ℤ) (e : isEdge S.grid S.dirs x) (l : i ∈ S.dirs)
    (o : x i % 2 = 1) {a : ℤ} (u : (S.grid i).vertex a) :
    S.step t (update x i a) = if t < (update x i a) S.F.k then 1 else 0 :=
  lim_at ⟨e.1.update (Or.inl ⟨u,not_false⟩),end_degree e.2 l o u.1⟩ _

lemma step_diff (j : t%2 = 1) (e : isEdge S.grid S.dirs x) :
    Forms.diff S.grid S.dirs (S.step t) x = if x S.F.k = t then 1 else 0 := by
  obtain ⟨i,l,o⟩ := has_dir e.2
  have u := (e.1 i).odd o
  rw [vertical_diff l o e.2,dir_val u,S.step_at _ e l o u.low,S.step_at _ e l o u.high]
  by_cases q : S.F.k = i
  · subst i
    simp only [update_self]
    split_ifs <;> first | omega | simp
  have w := unique_dir e.2 l o S.mem_k q
  rw [update_of_ne q,update_of_ne q,if_neg (by omega : x S.F.k ≠ t),cancel]

lemma sheet_flat (t : ℤ) : flux S.grid S.dirs (S.sheet t) = 0 := by
  rw [sheet,flux_write S.holds S.step_typed.diff,Forms.square]

lemma sheet_value (j : t%2 = 1) (x : Site d) :
    spins (S.sheet t) x = if isEdge S.grid S.dirs x ∧ x S.F.k = t then 1 else 0 := by
  by_cases e : isEdge S.grid S.dirs x
  · rw [spin_at _ (S.holds _ e.1),sheet,write,if_pos e,val_bit,S.step_diff j e]
    simp [e]
  rw [if_neg (fun h => e h.1)]
  by_cases l : x ∈ S.sites
  · rw [spin_at _ l,sheet,write,if_neg e];rfl
  exact dif_neg l

lemma sheet_toggle (j : t%2 = 1) (x : S.sites) :
    S.sheet t x = true ↔ isEdge S.grid S.dirs x ∧ x.val S.F.k = t := by
  have h := S.sheet_value j x
  rw [spin_at _ x.property] at h
  by_cases l : isEdge S.grid S.dirs x ∧ x.val S.F.k = t
  · rw [if_pos l] at h
    exact iff_of_true (by rw [← bit_val (S.sheet t x),h];decide) l
  rw [if_neg l] at h
  exact iff_of_false (by rw [← bit_val (S.sheet t x),h];decide) l

lemma sheet_read (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (l : S.edges ⊆ E) (j : t % 2 = 1) :
    x ∈ (S.checks E).read (S.sheet t) ↔
    isEdge S.grid S.dirs x ∧ x S.F.i = S.first ∧ x S.F.k = t := by
  rw [checks,p.read,S.sheet_flat,S.sheet_value j]
  by_cases a : isEdge S.grid S.dirs x
  · rw [S.on_pins l a]
    by_cases b : x S.F.k = t
    · simp [a,b,show t ≠ 0 by omega,show t ≠ 2*(S.m:ℤ) by omega]
    simp [a,b]
  simp [a]

def vertical (x : Site d) := FullLine S.rel S.dirs S.F.k x 0 (2*S.m)
def path (x : Site d) := line S.rel S.F.k x (2*S.m)
def parity (x : Site d) (s : Bits S.sites) := period S.rel S.F.k x (2*S.m) (spins s)

lemma parity_add (x : Site d) (s v : Bits S.sites) :
    S.parity x (s ⊻ v) = S.parity x s + S.parity x v := by
  have k : spins (s ⊻ v) = spins s + spins v := by
    funext y
    by_cases h : y ∈ S.sites
    · rw [Pi.add_apply,spin_at _ h,spin_at _ h,spin_at _ h,at_add,val_add]
    simp [spins,h]
  rw [parity,k,period_add];rfl

lemma parity_zero (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (h : S.vertical x) {s : Bits S.sites} (e : (S.checks E).read s = ∅) : S.parity x s = 0 := by
  obtain ⟨g,q,l⟩ := S.retracts.exactness (input_typed S.rel S.dirs s)
    ((flat_iff S.held).mp (p.flat e).1)
  unfold vertical at h
  rw [parity,← h.exact_period q]
  apply period_eq
  intro y j
  rw [l,input,lim_at (h.valid j)]

lemma parity_sheet (h : S.vertical x) (e : (S.rel S.F.k).edge t) :
    S.parity x (S.sheet t) = 1 := by
  unfold vertical at h
  have b : t < 2*(S.m:ℤ) := by have := h.max _ e.high; omega
  rw [parity,period,primitive,sum_eq_single_of_mem t (mem_segment.mpr ⟨e,b⟩)]
  · have a := h.active t e
    rw [row,S.sheet_value e.1,if_pos ⟨⟨S.active a.1,a.2⟩,update_self _ _ _⟩]
  intro u _ q
  rw [row,S.sheet_value e.1,if_neg (fun w => q ((update_self _ _ _).symm.trans w.2))]

end Slab
end Gibbs.Open3
