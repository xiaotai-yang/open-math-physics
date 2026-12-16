import Gibbs.LocalError.Noise

/-! # Compare all letter centers with a single center -/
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

def scaleAt (b : Site d → ℝ) (q : ℕ) (x : Site d) (ε : ℝ) (y : Site d) :=
  Weight.width x y ^ q * (b x + √ε)

lemma Shape.here (h : Shape q b₀) (x y : Site d) (ε : ℝ) :
    b₀ x + √ε ≤ scaleAt b₀ q x ε y := by
  have k : 1 ≤ Weight.width x y := le_trans (by norm_num) (Weight.three x y)
  exact le_mul_of_one_le_left (add_nonneg (h.nn _) (sqrt_nonneg _)) (one_le_pow₀ k)

lemma Shape.there (h : Shape q b₀) (x y : Site d) (ε : ℝ) :
    b₀ y ≤ scaleAt b₀ q x ε y :=
  (h.near x y).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _))
    (pow_nonneg (Weight.pos _ _).le _))

def cost (B : Binning.Bins r δ) (d : ℕ) (T C : ℝ) :=
  Multiplier.constant/2*C + (2*FilteredList.bound T)*(2*toll B d T C)

lemma cost_pos (B : Binning.Bins r δ) (d : ℕ) (l : 0 ≤ T) (k : 0 ≤ C) :
    0 < cost B d T C := by
  have y := Multiplier.constant_pos
  have a := FilteredList.bound_pos l
  have z := toll_pos B d T k
  unfold cost
  positivity

lemma sizes (B : Binning.Bins r δ) (l : 0 ≤ T)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (i : ↥H.sites × Index B) :
    ‖f (list B T H i)‖+‖g (H.energy.slide (1/2) (list B T H i))‖ ≤
      2*FilteredList.bound T := by
  rw [two_mul]
  exact add_le_add ((embed_norm _ _).trans (list_le B l H i))
    ((embed_norm _ _).trans (right_le B l H i))

end Gibbs.LocalError
