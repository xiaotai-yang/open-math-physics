import Gibbs.Parent.Norm
import Gibbs.Propagation.Agreement

/-! # Turning finite propagation into a comparison for filtered seeds -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

def radiusRate (d R : ℕ) (J : ℝ) := Modes.reduced (hamSpeed d R J)
lemma radiusRate_pos (d R : ℕ) (J : ℝ) : 0 < radiusRate d R J :=
  Modes.reduced_pos (hamSpeed_pos d R J).le

def Movement (d R : ℕ) (J K : ℝ) :=
  ∀ {Λ : Region d} {V : Interaction d} {G : Energy (Bits Λ)} {κ : Type}
    [Fintype κ] [DecidableEq κ] {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Energy κ}
    (x : Λ) (a : Axis) (n : ℕ),
    HermitianOn Λ V → RangeOn Λ V R → Incident Λ V J → G.mat = total Λ V →
    Agrees (hood_sub : hood Λ {x.val} (n+R) ⊆ Λ) (total Λ V) f E.mat →
    Orbit f G (onsite Λ (x,a)) E (f (onsite Λ (x,a)))
      (K*exp (-radiusRate d R J*n))

theorem movement (d R : ℕ) (j : 0 ≤ J) : ∃ K, 0 < K ∧ Movement d R J K := by
  obtain ⟨K,b,h⟩ := rotation_locality d R j
  refine ⟨K+2,by positivity,?_⟩
  intro Λ V G κ _ _ f E x a n l r y e z
  let P := onsite Λ (x,a)
  have p : ‖P‖ ≤ 1 := (onsite_norm _ _).le
  have k := modes_unit G p
  have w : ((G.modes P).embed f).UnitBound := by
    intro t
    rw [Modes.signal_embed]
    exact (embed_norm _ _).trans (k t)
  have o := modes_unit E ((embed_norm f _).trans p)
  have q : ∀ t, ‖((G.modes P).embed f).signal t - (E.modes (f P)).signal t‖ ≤
      K*exp (-(1/4)*n)*exp (hamSpeed d R J*|t|) := by
    intro t
    rw [Modes.signal_embed,Energy.modes_signal,Energy.modes_signal]
    let B := renameOp (readBit x.val) (pauli a)
    have c : ‖B‖ ≤ 1 := (embed_norm _ _).trans (pauli_norm a).le
    apply (h x n l r y e z B t).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) c) (exp_nonneg _)
  intro t
  have y₁ := Modes.interpolate w o b.le (hamSpeed_pos _ _ _).le q t
  rw [Modes.signal_embed,Energy.modes_signal,Energy.modes_signal] at y₁
  exact y₁

end Parent
end Gibbs
