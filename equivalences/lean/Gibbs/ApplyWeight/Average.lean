import Gibbs.ApplyWeight.Direction

/-! # Square an average and sum both its source and its center costs -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
  {D W : Op (μ × κ)}

variable {b c : H.sites → ℝ}

def line (H : Sample d) (x : Site d) (b : H.sites → ℝ) :=
  ∑ y : H.sites, w (step d) x y.val * b y

lemma local_sq (t : ∀ i, 0 ≤ b i) (a₀ : 0 ≤ a) (x : Site d) :
    avg H x b a ^ 2 ≤ Weight.budget d * (line H x b + Weight.budget d * a) := by
  have u := Smear.average_sq (fun y : H.sites => w (step d) x y.val)
    (fun y => √(b y+a)) univ (fun y => (w_pos _ _ _).le)
  simp only [sq_sqrt (add_nonneg (t _) a₀)] at u
  refine u.trans (mul_le_mul (Weight.row H.sites x) ?_
    (sum_nonneg fun y _ => mul_nonneg (w_pos _ _ _).le (add_nonneg (t _) a₀))
      (budget_pos d).le)
  simp only [mul_add,sum_add_distrib,←sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Weight.row H.sites x) a₀)

lemma total_line (t : ∀ i, 0 ≤ b i) :
    ∑ i : H.sites, line H i.val b ≤ Weight.budget d * (∑ i, b i) := by
  unfold line
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Weight.column H.sites j.val) (t j)

lemma total_sq (t : ∀ i, 0 ≤ b i) (u : ∀ i, 0 ≤ c i) :
    ∑ i : H.sites, avg H i.val b (c i)^2 ≤ Weight.budget d ^ 2 *
      ((∑ i, b i) + ∑ i, c i) := by
  apply (sum_le_sum (s:=univ) (fun i _ => local_sq t (u i) i.val)).trans
  rw [←Finset.mul_sum,sum_add_distrib,←Finset.mul_sum,sq,mul_assoc,mul_add (Weight.budget d) (∑ i, b i)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (total_line t) _) (budget_pos d).le

end Gibbs.ApplyWeight
