import Gibbs.Trim.Leg

/-! # Trading one spatial power for the width of the frequency interval -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}

lemma wide (k : 0 ≤ K) (m : 1 ≤ n) {s : ℕ} (w : n ≤ s) :
    (1+rate*n)*K*exp (-c*(s:ℝ))*(s:ℝ)^p ≤
      ((1+rate)*K*exp (-c*(s:ℝ)))*(s:ℝ)^(p+1) := by
  have v : 1+rate*n ≤ (1+rate)*s := by
    rw [add_mul,one_mul]
    exact add_le_add (Nat.one_le_cast.mpr (m.trans w))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) rate_pos.le)
  rw [pow_succ]
  calc
    _ ≤ (1+rate)*s*K*exp (-c*(s:ℝ))*(s:ℝ)^p := by gcongr
    _ = _ := by ring

lemma wide_tail {D : Layout d} {A : Op (D.V Λ)}
    (k : 0 ≤ K) (m : 1 ≤ n) (w : 2*R ≤ n)
    (g : Moment.Tail D x (2*R) ((1+rate*n)*K) c A)
    (v : ‖A‖ * (n:ℝ)^p ≤ ε)
    (u : ∀ s : ℕ, n ≤ s → ((1+rate)*K*exp (-c*(s:ℝ)))*(s:ℝ)^(p+1) ≤ ε) :
    Tiny D x p ε A := by
  refine Sandwich.tiny m v fun s h => ?_
  obtain ⟨Z,a,b⟩ := g s (w.trans h)
  exact ⟨Z,a,(mul_le_mul_of_nonneg_right b (by positivity)).trans
    ((wide k m h).trans (u s h))⟩

end Gibbs.Trim
