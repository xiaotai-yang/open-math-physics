import Gibbs.Loop.Distinguish

/-! # A common bit locally readable on two separated regions -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

def shared (F : Frame d) (s : Bits (volume d n)) :=
  parity F true (corrected (model F true n) s) 0

theorem flip (F : Frame d) (l : 0 < n) (s : Bits (volume d n)) :
    shared F (s ⊻ sheet F true n) = shared F s + 1 := by
  rw [shared,translate (flat_sheet _ _),parity_add,toggled l,shared]

lemma shared_at (l : 0 < n) (o : Good (model F true n) 50 n s)
    (h : a = 0 ∨ a = side n) :
    parity F true (corrected (model F true n) s) a = shared F s := by
  rcases h with rfl|rfl
  · rfl
  · exact transport (flat_corrected (wide F l) (fixes F true n) o)

def band (F : Frame d) (n : ℕ) (a : ℤ) := tube (volume d n) (face F n a) n

theorem both_read (l : 0 < n) (h : a = 0 ∨ a = side n)
    (o : Good (model F true n) 50 n s) (v : Good (model F true n) 50 n u)
    (q : Match (band F n a) s u) : shared F s = shared F u := by
  have j : Decode.Distant (model F true n) (zeros _) (face F n a) n := by
    rw [Decode.Distant,Code.zero]
    exact fun _ _ _ w => (notMem_empty _ w).elim
  have e : Match (band F n a) s (u ⊻ zeros _) := by rw [Parity.add_zero];exact q
  have k := decoding (contains F true n) l (wide F l) (fixes F true n) o v e j
  rw [Parity.add_zero] at k
  rw [← shared_at l o h,← shared_at l v h]
  exact parity_local k


end Gibbs.Loop
