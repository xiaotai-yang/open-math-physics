import Gibbs.Twins.Coordinates

/-! # Bounds on two rectangular orbits -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}
variable {v : ι → ℝ} {X₁ : ι → Op μ} {X₂ : ι → Op κ} {Z₁ : ι → Matrix μ κ ℂ}

def orbit (v : ι → ℝ) (Z : ι → Matrix μ κ ℂ) (s t : ℝ) :=
  ∑ j, (phase (v j) t * (exp (s*v j):ℂ)) • Z j

def Bound (v : ι → ℝ) (Z : ι → Matrix μ κ ℂ) (a : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ t, matHsNorm (orbit v Z s t) ≤ a*exp (π*|t|)

def entries (Z : ι → Matrix μ κ ℂ) (j : ι) (i : μ × κ) := Z j i.1 i.2

omit [DecidableEq μ] [DecidableEq κ] in
lemma Bound.wide (h : Bound v Z₁ a) : Multiplier.Wide v (entries Z₁) a := by
  intro s k t
  have e : cart (signal v (tiltModes v (entries Z₁) s) t) = flat (orbit v Z₁ s t) := by
    apply congrArg cart
    funext x
    simp only [signal,tiltModes,entries,orbit,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,mul_assoc]
  rw [e,flat_norm]
  exact h s k t

omit [DecidableEq μ] [DecidableEq κ] in
lemma Bound.map {ν τ : Type} [Fintype ν] [Fintype τ]
    (h : Bound v Z₁ a) (M : Matrix μ κ ℂ →ₗ[ℂ] Matrix ν τ ℂ)
    (p : ∀ Z, matHsNorm (M Z) ≤ matHsNorm Z) :
    Bound v (fun i => M (Z₁ i)) a := by
  intro s k t
  have e : orbit v (fun i => M (Z₁ i)) s t = M (orbit v Z₁ s t) := by
    simp only [orbit,map_sum,map_smul]
  rw [e]
  exact (p _).trans (h s k t)

end Gibbs.Twins
