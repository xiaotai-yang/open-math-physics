import Gibbs.PairGain.Input

/-! # The memory partners have the same total square as the original jumps -/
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

omit [DecidableEq ι] in
lemma transport (h : Jumps L B V₀) (m : Stationary L ρ)
    {W : ι → Op μ} (p : ρ.Faithful)
    (j : ∀ i, V₀ i * ρ.eval sqrt = ρ.eval sqrt * W i)
    (k : B * ρ.eval sqrt = ρ.eval sqrt * Bᴴ) :
    ∑ i, W i * (W i)ᴴ = Bᴴ+B := by
  let R := ρ.eval sqrt
  have a : Rᴴ = R := (State.sqrt_hermitian ρ).eq
  have b : R*Bᴴ = B*R := k.symm
  have z (i : ι) : V₀ i * ρ.mat * (V₀ i)ᴴ = R * (W i*(W i)ᴴ) * R := by
    rw [←ρ.sqrt_square,←Matrix.mul_assoc,Matrix.mul_assoc _ _ (V₀ i)ᴴ]
    rw [show ρ.eval sqrt * (V₀ i)ᴴ = (V₀ i*R)ᴴ by rw [conjTranspose_mul,a]]
    change V₀ i*R*(V₀ i*R)ᴴ = _
    rw [show V₀ i*R = R*W i from j i,conjTranspose_mul,a,Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have e := stationary h m
  rw [out] at e
  simp_rw [z] at e
  rw [←Finset.sum_mul,←Finset.mul_sum] at e
  have l : R * (∑ i, W i * (W i)ᴴ) * R = R * (Bᴴ+B) * R := by
    rw [e,←ρ.sqrt_square,Matrix.mul_add,Matrix.add_mul,b]
    change B*(R*R) + R*R*Bᴴ = B*R*R + R*B*R
    rw [Matrix.mul_assoc B R R,Matrix.mul_assoc R R Bᴴ,b,Matrix.mul_assoc]
  let T := ρ.spectrumLog.power (-(1/2))
  have w := congrArg (fun U => T*U*T) l
  simp only [←Matrix.mul_assoc,show T*R=1 from Ordered.inv_root p,Matrix.one_mul] at w
  simpa only [Matrix.mul_assoc,show R*T=1 from Ordered.root_inv p,Matrix.mul_one] using w

end Gibbs.PairGain
