import Gibbs.Trim.Incident

/-! # Four commutator bounds including the reference Hamiltonian -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
variable {e : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}
  {A : Λ → Axis → Op (Bits Λ)} {X : Op μ} {Z : Op κ}

open Axes

structure Four (X : Op μ) (Z : Op κ) (H : Sample d) (e : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (x : Site d) (q : ℕ) (b C : ℝ) : Prop where
  logs : Triple X Z e g x q b
  energy : Bare (leftOp μ κ (e (field H))) (tensorOp e g) x q C
  pos : 0 ≤ b
  incident : 0 ≤ C

variable {e₀ : Op H.Space →⋆ₐ[ℂ] Op μ} {g₀ : Op H.Space →⋆ₐ[ℂ] Op κ}

theorem uniform_four (h : Regular F) (q : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ n ∧ 0 ≤ C ∧
      ∀ {H : Sample d}, H ∈ F → ∀ {μ κ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
        [Fintype κ] [DecidableEq κ] [Nonempty κ] {X : Op μ} {Z : Op κ}
        {e : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ} {x : Site d} {K : ℝ},
          X.PosDef → Z.PosDef → 0 < K → RealForm g → Shield X Z e g (test H n) x q K →
            Four X Z H e g x q (2*K) C := by
  obtain ⟨n,a,f⟩ := accurate h q
  obtain ⟨R,J,i⟩ := h
  have p := Ordered.scale_nonneg d R i.nonneg
  refine ⟨n,_,a,p,?_⟩
  intro H v μ κ _ _ _ _ _ _ X Z e g x K u l k r s
  exact ⟨lift u l k r (fun z j => cut_star _ (onsite_hermitian _ _) _) s (f v),
    field_bare i v e g x q,by positivity,p⟩

def combined (X Z M A : Op μ) : ℝ :=
  Axes.size (LogBound.half X) A + Axes.size (LogBound.half Z) A +
    Axes.size (LogBound.weight X Z) A + Axes.size M A

end Gibbs.Trim
