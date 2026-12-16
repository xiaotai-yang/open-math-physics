import Gibbs.Radical.Coefficient

/-! # A matrix path ending at the relative square root -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def packet (ρ σ : State μ) (g : μ → μ → ℝ) : Op μ :=
  σ.U * (Matrix.of fun j i => (g i j : ℂ)*star (ρ.overlap σ i j)) * ρ.Uᴴ

def path (ρ σ : State μ) (s : ℝ) :=
  packet ρ σ (fun i j => coeff (ρ.p i) (σ.p j) s)

lemma start (ρ : State μ) (v : σ.Faithful) : path ρ σ 0 = 0 := by
  have e : (Matrix.of fun j i =>
      (coeff (ρ.p i) (σ.p j) 0 : ℂ)*star (ρ.overlap σ i j)) = (0 : Op μ) := by
    ext i j : 1
    rw [of_apply,coeff_zero _ (v i),Complex.ofReal_zero,zero_mul,Matrix.zero_apply]
  rw [path,packet,e,mul_zero,zero_mul]

lemma finish (u : ρ.Faithful) (v : σ.Faithful) :
    root σ.mat * path ρ σ 1 = root ρ.mat := by
  let G : Op μ := Matrix.of fun j i =>
    (coeff (ρ.p i) (σ.p j) 1 : ℂ)*star (ρ.overlap σ i j)
  have e : diagonal (fun j => (√(σ.p j):ℂ)) * G =
      σ.overlap ρ * diagonal (fun i => (√(ρ.p i):ℂ)) := by
    ext j i : 1
    have w : star (ρ.overlap σ i j) = σ.overlap ρ j i := by
      rw [←conjTranspose_apply,State.overlap,conjTranspose_mul,conjTranspose_conjTranspose]
      rfl
    unfold G
    rw [diagonal_mul,mul_diagonal,of_apply,coeff_one (u i),w,
      ←mul_assoc,←Complex.ofReal_mul,mul_div_cancel₀ _ (sqrt_pos.mpr (v j)).ne',mul_comm]
  change root σ.mat * (σ.U * G * ρ.Uᴴ) = _
  rw [root_eval,root_eval,State.eval,State.eval]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc σ.Uᴴ σ.U,σ.star_mul_U,one_mul,← Matrix.mul_assoc (diagonal _),
    e,State.overlap]
  simp only [← Matrix.mul_assoc,State.U_mul_star,one_mul]

lemma packet_sum (ρ σ : State μ) (g : μ → μ → ℝ) :
    packet ρ σ g = ∑ j, ∑ i, g i j •
      (σ.U * Matrix.single j i (star (ρ.overlap σ i j)) * ρ.Uᴴ) := by
  unfold packet
  rw [matrix_eq_sum_single (Matrix.of _)]
  simp only [Matrix.of_apply,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [←smul_mul_assoc,←mul_smul_comm]
  have e : g i j • Matrix.single j i (star (ρ.overlap σ i j)) =
      Matrix.single j i (↑(g i j) * star (ρ.overlap σ i j)) := by
    ext a b : 1
    simp [Matrix.single_apply,Complex.real_smul]
  rw [e]

end Gibbs.Radical

