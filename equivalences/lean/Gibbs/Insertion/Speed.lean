import Gibbs.Insertion.Detection

/-! # One time interval for all finite volumes -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


structure Short (d R : ℕ) (J ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/4
  series : ρ * speed d R J ≤ 1/2
  rate : 8*multiplier d R*J*ρ ≤ 1

lemma short_exists (d R : ℕ) (j : 0 ≤ J) : ∃ ρ, Short d R J ρ := by
  let B := 4+2*speed d R J+8*multiplier d R*J
  have h := speed_nonneg d R j
  have p := mul_nonneg (multiplier_pos d R).le j
  have e : 0 < B := by unfold B; linarith
  refine ⟨1/B,by constructor <;> (unfold B; unfold B at e; field_simp; linarith)⟩

variable {ρ : ℝ} {z : ℂ}

lemma Guard.rate (o : Guard F X R J ε K u) (p : 0 ≤ K) (i : Y ⊆ Λ)
    (h : Supported (X ∪ Y) A) (v : Residual Λ X V R J ε) (r : RangeOn Λ D R)
    (y : Incident Λ D J) (l : 0 ≤ u) (t : u ≤ ρ) (g : Short d R J ρ) (b : ‖z‖ ≤ ρ) :
    ‖F (brack (run (total Λ D) z (total Λ V)) A)‖ ≤
      K/2*‖A‖*(penalty R J ε X Y u*cost R J ε X Y) := by
  have w := v.globalRate
  have c := multiplier_pos d R
  have a := o.detect p i h w l ((mul_le_mul_of_nonneg_left t (by positivity)).trans g.rate)
  rw [comm_norm]
  apply (v.run_bound a r y ((mul_le_mul_of_nonneg_right b
    (speed_nonneg _ _ w)).trans g.series)).trans
  unfold cost
  exact le_of_eq (by ring)

end Gibbs.Insertion

