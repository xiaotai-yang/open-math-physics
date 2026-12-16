import Gibbs.PairGain.Surplus
import Gibbs.PairGain.Bound

/-! # Both normalized lists may be amplified to different idle systems -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.PairGain
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}
open CommonFlow Synthesis
variable {V₀ : ι → Op μ} {B₀ : ι → Op κ}
  {D₀ : Energy μ} {P : Op μ} {ρ : State μ}
variable {R M₀ : Op μ} {T₁ : ι → Matrix μ κ ℂ}

def jumps (D : Energy μ) (P : Op μ) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  fun i => leftOp μ κ ((frame D).list P i)
def companions (D : Energy μ) (P : Op μ) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  fun i => leftOp μ κ (D.slide (1/2) ((frame D).list P i))

lemma lift_one (l : X ≤ 1) : leftOp μ κ X ≤ 1 := by
  have v := (Matrix.le_iff.mp l).kronecker (PosSemidef.one (n:=κ) (R:=ℂ))
  rwa [←left_test,map_sub,map_one,←Matrix.le_iff] at v

lemma jumps_le (D : Energy μ) (v : ‖P‖ ≤ 1) :
    ∑ i, (jumps D P κ i)ᴴ * jumps D P κ i ≤ 1 := by
  have z := lift_one (κ:=κ) (gram_le D v)
  rw [gram,←sum_gram ((frame D).jumps P) (CKG.single_unital D P)] at z
  simpa only [map_sum,map_mul,embed_star] using z

lemma companions_le [Nonempty μ] (D : Energy μ) (p : P.IsHermitian) (v : ‖P‖ ≤ 1) :
    ∑ i, companions D P κ i * (companions D P κ i)ᴴ ≤ 1 := by
  have z := lift_one (κ:=κ) (gram_le D v)
  rw [←partner D p] at z
  simpa only [map_sum,map_mul,embed_star] using z

end Gibbs.PairGain
