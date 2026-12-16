import Gibbs.Start.Initial

/-! # Every positive enlargement of the actual cell squares qualifies -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}

def square (Y : Matrix μ κ ℂ) (A : Op (μ × κ)) :=
  Shift.act A Y * (Shift.act A Y)ᴴ

def base (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (i : H.sites) :=
  ∑ j : Axis, ∑ u ∈ B.points, square Y (cell B H f g (i,j) u)

omit [DecidableEq μ] [DecidableEq κ] in
lemma square_nn (Y : Matrix μ κ ℂ) (A : Op (μ × κ)) : 0 ≤ square Y A :=
  (posSemidef_self_mul_conjTranspose _).nonneg

lemma holds {R : H.sites → Op μ} (a : ∀ i, base B H f g Y i ≤ R i) :
    Covers B H f g Y R := by
  have z (i : H.sites) (j : Axis) :
      0 ≤ ∑ u ∈ B.points, square Y (cell B H f g (i,j) u) :=
    sum_nonneg fun _ _ => square_nn _ _
  refine ⟨fun i => le_trans (sum_nonneg (fun j _ => z i j)) (a i),?_⟩
  rintro ⟨i,j⟩ u k
  have h : square Y (cell B H f g (i,j) u) ≤
      ∑ u ∈ B.points, square Y (cell B H f g (i,j) u) :=
    single_le_sum (fun _ _ => square_nn _ _) k
  exact h.trans ((single_le_sum (fun j _ => z i j) (mem_univ j)).trans
    ((a i).trans (le_add_of_nonneg_left (posSemidef_self_mul_conjTranspose Y).nonneg)))

end Gibbs.Start
