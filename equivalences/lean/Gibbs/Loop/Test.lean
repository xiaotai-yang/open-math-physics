import Gibbs.Loop.Operator

/-! # Distant observables with covariance bounded below -/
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

lemma signs (x : 𝔹) :
    Signals.sign (x+1 = 0) = -Signals.sign (x = 0) := by
  have h : x = 0 ∨ x = 1 := by revert x;decide
  rcases h with rfl|rfl <;> simp [Signals.sign]

lemma fair (F : Frame d) (l : 0 < n) (p : ℝ) :
    Signals.avg (model F true n) p (fun s => Signals.sign (shared F s = 0)) = 0 :=
  Signals.balanced (flat_sheet F n) p (fun s => by rw [flip F l];exact signs _)

theorem correlated (l : 0 < n)
    (e : Signals.Accurate (model F true n) (Real.exp (-K)) n)
    (i : band F n 0 ⊆ volume d n) (j : band F n (side n) ⊆ volume d n) :
    ∃ (A : Op (Bits (band F n 0))) (B : Op (Bits (band F n (side n)))),
      ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ 1/2 ≤ ‖covariance (instanceAt F true K n).target
        (localOp i A) (localOp j B)‖ := by
  refine Signals.correlated i j (kernel F true K n) e (fun s => shared F s = 0) (fair F l _) ?_ ?_
  · intro s t v u b
    simp only [both_read l (Or.inl rfl) v u b]
  · intro s t v u b
    simp only [both_read l (Or.inr rfl) v u b]

lemma present (F : Frame d) (n : ℕ) :
    (band F n 0).Nonempty ∧ (band F n (side n)).Nonempty := by
  obtain ⟨a,b⟩ := endpoints F n
  exact ⟨a.mono (sub_hood (face_sub _ _ _)),b.mono (sub_hood (face_sub _ _ _))⟩


end Gibbs.Loop
