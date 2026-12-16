import Gibbs.FirstOrder.Sum

/-! # The logarithmic and reference commutators enter only once -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

def index (d p q : ℕ) := d+(q+p)+2

def rate (B : Binning.Bins r δ) (d p q : ℕ) (K T : ℝ) :=
  1 + Axes.cost d (q+p) * (3*(2*FilteredList.amplitude B d T)+K)

lemma rate_pos (B : Binning.Bins r δ) (d p q : ℕ) (T : ℝ) (l : 0 ≤ K) :
    0 < rate B d p q K T := by
  have := Axes.cost_strict d (q+p)
  have := FilteredList.amplitude_pos B d T
  unfold rate
  positivity

lemma subtract (L M V : Op ν) :
    Axes.size (L-M) V ≤ Axes.size L V + Axes.size M V := by
  rw [Axes.size,Matrix.sub_mul,Matrix.mul_sub,sub_sub_sub_comm]
  exact norm_sub_le _ _

lemma combine (a : ‖V‖ ≤ b) (L M R S : Op ν)
    (e : Axes.size R V + Axes.size L V + Axes.size S V + Axes.size M V ≤
        K * width x z ^ k * b) :
    charge (L-M) V ≤ (1+K)*width x z ^ k*b := by
  have j : 1 ≤ width x z := le_trans (by norm_num) (three x z)
  have r : 0 ≤ Axes.size R V := norm_nonneg _
  have s : 0 ≤ Axes.size S V := norm_nonneg _
  have w := le_mul_of_one_le_left ((norm_nonneg V).trans a) (one_le_pow₀ (n:=k) j)
  rw [charge]
  linarith [subtract L M V]

lemma compatible (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) :
    Gradient.Compatible H.energy f (f (Trim.field H)) := by
  have k := Gradient.physical H.energy f 0
  rw [Complex.ofReal_zero,zero_smul,zero_sub,←neg_smul,←Complex.ofReal_neg,
    ←neg_div] at k
  rw [Trim.field,map_smul]
  exact k

end Gibbs.FirstOrder
