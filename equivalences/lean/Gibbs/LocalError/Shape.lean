import Gibbs.LocalError.Restriction

/-! # One nonnegative function of the center bounds every local direction -/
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

structure Shape (q : ℕ) (b : Site d → ℝ) : Prop where
  nn : ∀ x, 0 ≤ b x
  near : ∀ x y, b y ≤ Weight.width x y ^ q * b x

def Reads (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (q : ℕ) (b : Site d → ℝ) :=
  ∀ {x : Site d} {C : ℝ} {A : Op (Block H)},
    Tiny (Layout.data d) x q C A → A * (reference H).mat = 0 →
        matHsNorm (Shift.act (tensorOp f g A) Y) ≤ C*b x

def bound (w : Vacuum (plus G)) (ρ : State ((plus G).V Λ)) (q : ℕ) (u : ℝ) (x : Site d) :=
  Nearest.factor q * u * Smear.avg w ρ q x

variable {ρ : State ((plus G).V Λ)}

lemma shape (w : Vacuum (plus G)) (ρ : State ((plus G).V Λ)) (q : ℕ) (a : 0 ≤ u) :
    Shape q (bound w ρ q u) := by
  have k := mul_nonneg (Nearest.factor_pos q).le a
  refine ⟨fun _ => mul_nonneg k (Smear.avg_nn _ _ _ _),fun x y => ?_⟩
  exact (mul_le_mul_of_nonneg_left (Smear.compare w ρ q x y) k).trans_eq
    (mul_left_comm _ _ _)

lemma total (w : Vacuum (plus G)) (ρ : State ((plus G).V Λ)) (l : step d ≤ q)
    (u : ℝ) :
    ∑ i : Λ, bound w ρ q u i.val ^ 2 ≤
      (Nearest.factor q*u * budget d)^2 * Smear.totalCost w ρ := by
  simp only [bound,mul_pow,←mul_sum]
  rw [mul_assoc ((Nearest.factor q)^2*u^2)]
  exact mul_le_mul_of_nonneg_left (Smear.sum_avg w ρ l) (by positivity)

end Gibbs.LocalError
