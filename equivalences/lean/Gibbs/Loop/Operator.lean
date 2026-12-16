import Gibbs.Loop.Shared
import Gibbs.Signals.Exterior

/-! # The loop responds by order one to an admissible distant change -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}
open Matrix
open scoped Matrix.Norms.L2Operator
variable {K : ℝ}

def instanceAt (F : Frame d) (c : Bool) (K : ℝ) (n : ℕ) :=
  sample (bans F c) (axes F) K (side n)

lemma kernel (F : Frame d) (c : Bool) (K : ℝ) (n : ℕ) :
    (instanceAt F c K n).energy.mat = Signals.cost (model F c n) K (zeros _) := by
  rw [Sample.energy_mat]
  change total (volume d n) (table (bans F c (side n)) 0 (side n) (axes F) K) = _
  unfold model W volume
  rw [Signals.cost,Signals.op,energy (Subset.refl (volume d n))]
  simp only [Parity.add_zero]

lemma untouched (l : 0 < n) (s t : Bits (volume d n))
    (u : AgreeOff (hood (volume d n) (outer F n) n) s t) :
    (model F false n).read s ∩ (model F false n).read (sheet F false n) =
      (model F false n).read t ∩ (model F false n).read (sheet F false n) := by
  ext x
  rw [mem_inter,mem_inter]
  by_cases a : x ∈ (model F false n).read (sheet F false n)
  · rw [and_iff_left a,and_iff_left a]
    apply read_near (contains F false n)
    intro i j
    apply u i
    intro h
    obtain ⟨_,y,m,w⟩ := mem_hood.mp h
    obtain ⟨_,z,k,o⟩ := mem_hood.mp m
    obtain ⟨_,v,b,t⟩ := mem_hood.mp j
    rw [mem_singleton.mp b] at t
    exact separated l _ k _ a (((o.trans w).trans t.symm).mono (by omega))
  · simp [a]

theorem responds (l : 0 < n)
    (e : Signals.Accurate (model F false n) (Real.exp (-K)) n)
    (i : outer F n ⊆ volume d n) :
    ¬InsensitiveAt (instanceAt F false K n) (outer F n) i n (1/2) := by
  have q := kernel F false K n
  obtain ⟨A,a,v⟩ := Signals.visible i q e (fun _ _ => distinguish l)
  obtain ⟨B,b⟩ := Signals.exterior q (untouched (F := F) l)
  intro h
  have m := h B A
  change ‖B.value (instanceAt F false K n).energy (localOp i A) -
      (instanceAt F false K n).energy.gibbs.mean (localOp i A)‖ ≤ 1/2 * ‖A‖ at m
  rw [b] at m
  exact (show (1:ℝ) ≤ 1/2 * 1 from v.trans (m.trans
    (mul_le_mul_of_nonneg_left a (by norm_num)))) |>.not_gt (by norm_num)


end Gibbs.Loop
