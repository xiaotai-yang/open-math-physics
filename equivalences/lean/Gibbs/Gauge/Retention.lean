import Gibbs.Gauge.Cell

/-! # Local measurement before and after restricting a sample -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

variable {b : Bans d} {w : ℕ}

lemma cell_measure (W : Box d) (I : Finset (Fin d)) (a : cell x ⊆ Λ) (s : Bits Λ) :
    flux W I (selectBits a s) x = flux W I s x := by
  have j (y) (i : y ∈ cell x) : input W I (selectBits a s) y = input W I s y := by
    simp only [input,limit,spin_at _ i,spin_at _ (a i),selectBits]
  rw [flux,flux,Forms.diff,Forms.diff,sum_apply,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (W i).edge (x i)
  · rw [dir_val h,dir_val h,j _ (next h.1 le_rfl (by omega)),j _ (next h.1 (by omega) le_rfl)]
  · rw [dir,dir,diff_off h,diff_off h]

lemma box_sub (u : cube y a ⊆ cube z w) (b : Bans d) :
    Forms.Sub (box b y a) (box b z w) := by
  have p : y ∈ cube y a := mem_cube.mpr fun _ => by omega
  have q : (fun i => y i + a) ∈ cube y a := mem_cube.mpr fun _ => by omega
  exact ⟨fun i => (mem_cube.mp (u p) i).1,fun i => (mem_cube.mp (u q) i).2,fun _ => rfl⟩

lemma input_sub (u : Forms.Sub V W) (I : Finset (Fin d)) (s : Bits Λ) :
    input V I s = limit (Active V) (input W I s) := by
  funext x
  by_cases p : Active V x
  · simp [input,limit,isEdge,p,u.active p]
  · simp [input,limit,isEdge,p]

lemma flux_sub (u : Forms.Sub V W) (I : Finset (Fin d)) (s : Bits Λ) :
    flux V I s = limit (Active V) (flux W I s) := by
  rw [flux,input_sub u,restriction (input_typed W I s) u];rfl

def carrier (b : Bans d) (z : Site d) (w : ℕ) :=
  (cube z w).filter (Active (box b z w))

lemma retained (u : cube y a ⊆ cube z w) (i : x ∈ carrier b z w)
    (s : Bits (cube y a)) :
    cell x ⊆ cube y a ∧ flux (box b z w) I s x ≠ 0 ↔
      x ∈ (code (box b y a) I _).read s := by
  rw [read_flux (holds b y a),flux_sub (box_sub u b)]
  refine ⟨fun h => ?_,fun h => ⟨inside (lim_use h).1,(lim_use h).2⟩⟩
  rw [lim_at (active_of_inside (mem_filter.mp i).2 h.1)]
  exact h.2

lemma members (u : cube y a ⊆ cube z w) (s : Bits (cube y a)) :
    (code (box b y a) I _).read s ⊆ carrier b z w :=
  fun _ h => mem_filter.mpr ⟨u (mem_filter.mp h).1,
    (box_sub u b).active (flux_typed _ _ s _ ((read_flux (holds _ _ _)).mp h)).1⟩


end Gibbs.Gauge
