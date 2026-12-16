import Gibbs.Start.Squares

/-! # The initial metric estimate uniform over all memories and all admissible corrections -/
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

lemma Covers.nonneg {R : H.sites → Op μ} (b : Covers B H f g Y R) (k : (Y*Yᴴ).PosDef) :
    0 ≤ potential B H f g Y R :=
  sum_nonneg fun j _ => sum_nonneg fun _ _ =>
    Information.nonneg (k.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp
      (b.positive j.1))) k _

theorem uniform (h : Qualitative F) (v : Regular F) (l : step d ≤ p+p)
    (s : step d ≤ q) : ∃ (S : Setup F p q) (K : ℝ), 0 < K ∧
      ∀ H ∈ F, ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
        {ρ : State (H.Space × κ)} {σ : State κ},
        ρ.Faithful → σ.Faithful → ∀ D : H.sites → Op (H.Space × κ),
        (∀ i, base S.bins H (leftOp H.Space κ) (leftOp H.Space κ) (ρ.eval sqrt) i ≤ D i) →
        potential S.bins H (leftOp H.Space κ) (leftOp H.Space κ) (ρ.eval sqrt) D ≤
          K * production H σ ρ := by
  obtain ⟨S⟩ := FirstOrder.uniform h v q l
  obtain ⟨b⟩ := Weighted.uniform S v s
  refine ⟨S,needed b,needed_pos b,?_⟩
  intro H k κ _ _ _ ρ σ j o D a
  obtain ⟨L,u⟩ := S.controls H k
  exact initial b k u j o (holds a)

end Gibbs.Start
