import Gibbs.Turn.Derivative

/-! # A differentiable exchange on doubled spins -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}
  {χ : Site d → ℝ}
  {B₁ B₂ : Op (Block H)}
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}
open Rotation
variable {W : Op (Block H)} {e : W ∈ unitary _} {ξ : State (Block H)}
  {η : State (Block H × κ)} {Q : Op μ} {V : Op μ} {P₀ : State (μ × κ)}
variable {Z₀ : ℝ → Op μ} {U₀ : ℝ → Op (Block H)} {time : ℝ}

structure Route (H : Sample d) (p q : ℕ) (a r time : ℝ) (W : Op (Block H)) where
  V : H.sites → Op (Block H)
  stages : ℝ → Op (Block H)
  duration : 0 ≤ time
  directions : Directions H p q a V
  unit : ∀ s, stages s ∈ unitary _
  start : stages 0 = 1
  finish : stages time = W
  derivative : ∀ s, HasDerivAt stages ((∑ i, V i) * stages s) s
  localize : ∀ s ∈ Set.Icc 0 time, Preserves H (unit s) (level d) r

lemma starts (l : Route H p q a r time W) (R : State (Block H × κ)) :
    (rotate (l.unit 0) R).mat = R.mat := by
  rw [rotate_mat,Triple.turn_apply,l.start,map_one,Rotation.act_one]

lemma ends (l : Route H p q a r time W) (e : W ∈ unitary _) (R : State (Block H × κ)) :
    (rotate (l.unit time) R).mat = (rotate e R).mat := by
  rw [rotate_mat,rotate_mat,Triple.turn_apply,Triple.turn_apply,l.finish]

lemma distance {f : ℝ → ℝ} (l : 0 ≤ time)
    (w : ∀ s ∈ Set.Icc 0 time, ∃ r, HasDerivAt f r s ∧ |r| ≤ C) :
    |f time - f 0| ≤ C * time := by
  have m (s : ℝ) (h : s ∈ Set.Icc 0 time) :
      HasDerivWithinAt f (deriv f s) (Set.Icc 0 time) s ∧ ‖deriv f s‖ ≤ C := by
    obtain ⟨v,k,z⟩ := w s h
    rw [k.deriv,Real.norm_eq_abs]
    exact ⟨k.hasDerivWithinAt,z⟩
  have t := (convex_Icc (0:ℝ) time).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s h ↦ (m s h).1) (fun s h ↦ (m s h).2) (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg l] using t


end Gibbs.Turn
