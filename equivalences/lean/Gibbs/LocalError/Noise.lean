import Gibbs.LocalError.Trace

/-! # The column regularization costs only the square root of the noise -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
open FilteredList Envelope
variable {X L : Op μ} {J' N : Op κ} {m : Op μ}

lemma scalar_root (x y u v w : ℝ) (n : 0 ≤ x) (k : 0 ≤ y) (l : 0 ≤ u)
    (t : 0 ≤ v) (e : w ≤ 4*(x*(y*u)^2) + 2*v) :
    √w ≤ (2*√x*y+2)*(u+√v) := by
  have r : √w ≤ 2*√x*y*u + 2*√v := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,e.trans ?_⟩
    rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt n,mul_pow (2:ℝ) (√v),sq_sqrt t]
    nlinarith [show 0 ≤ 2*(2*√x*y*u)*(2*√v) by positivity]
  exact r.trans (by nlinarith [show 0 ≤ 2*√x*y*√v by positivity])

def toll (B : Binning.Bins r δ) (d : ℕ) (T C : ℝ) :=
  2*√(cap B d T)*C+2

lemma toll_pos (B : Binning.Bins r δ) (d : ℕ) (T : ℝ) (k : 0 ≤ C) :
    0 < toll B d T C := by unfold toll;positivity

lemma Controls.sqrt_mass (v : Controls B T H f g Y C b₀)
    (s : Shape q b₀) (w : step d ≤ p+p) (k : 0 ≤ C)
    (h : Result B T H x (q+p) f g Y L X) (n : Envelope.mass L ≤ ε) :
    √(Envelope.mass X) ≤ toll B d T C * (b₀ x + √ε) := by
  have e := (Envelope.nonneg h.base).trans n
  exact scalar_root _ _ _ _ _ (cap_nn B d T) k (s.nn _) e
    ((v.mass s w k h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left n zero_le_two)))

end Gibbs.LocalError
