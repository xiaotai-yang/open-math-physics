import Gibbs.Gauge.Read

/-! # From edge fields back to physical bit strings, including idle qubits -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

def Holds (W : Box d) (Λ : Region d) := ∀ x, Active W x → x ∈ Λ
lemma read_flux (p : Holds W Λ) :
    x ∈ (code W I Λ).read s ↔ flux W I s x ≠ 0 :=
  ⟨fun i => (mem_filter.mp i).2,fun h =>
    mem_filter.mpr ⟨p _ (flux_typed W I s x h).1,h⟩⟩

lemma flat_iff (p : Holds W Λ) : (code W I Λ).read s = ∅ ↔ flux W I s = 0 := by
  constructor
  · intro u
    funext x
    by_contra v
    exact notMem_empty x (u ▸ (read_flux p).mpr (show flux W I s x ≠ 0 from v))
  · intro u
    exact eq_empty_iff_forall_notMem.mpr fun x i => (read_flux p).mp i (congrFun u x)

def write (W : Box d) (I : Finset (Fin d)) (f : Forms.Field d) (w : Bits Λ) : Bits Λ :=
  fun x => if isEdge W I x then bit (f x) else w x

lemma input_write (p : Holds W Λ) (q : Typed W I 1 f) (w : Bits Λ) :
    input W I (write W I f w) = f := by
  funext x
  by_cases u : isEdge W I x
  · rw [input,lim_at u,spin_at _ (p _ u.1)]
    simp only [write,if_pos u,val_bit]
  · rw [input,lim_off u]
    exact (Classical.byContradiction fun z => u (q _ z) : f x = 0).symm

lemma flux_write (p : Holds W Λ) (q : Typed W I 1 f) (w : Bits Λ) :
    flux W I (write W I f w) = Forms.diff W I f := by rw [flux,input_write p q]

lemma living (h : Lives X s) (u : ∀ x, f x ≠ 0 → x ∈ X) :
    Lives X (write W I f s) := by
  intro x j
  have z : f x = 0 := Classical.byContradiction fun n => j (u _ n)
  simp [write,z,bit,h x j]

lemma agrees (h : Match X s t)
    (u : ∀ x ∈ X, isEdge W I x → f x = input W I t x) :
    Match X (write W I f s) t := by
  intro x j
  rw [write]
  split
  next i => rw [u _ j i,input,lim_at i,spin_at _ x.property,bit_val]
  next => exact h x j


end Gibbs.Gauge
