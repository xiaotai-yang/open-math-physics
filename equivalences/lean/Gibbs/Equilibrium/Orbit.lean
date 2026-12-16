import Gibbs.Equilibrium.Words

/-! # Converting a weighted commutator to an entry of the variance -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

def orbit (U L : Op μ) := U * L * Uᴴ

omit [DecidableEq μ] in
lemma orbit_real (h : L.IsHermitian) (U : Op μ) : (orbit U L).IsHermitian := by
  rw [orbit,IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

lemma orbit_mul {U : Op μ} (p : U ∈ unitary _) (L : Op μ) :
    orbit U L * orbit U L = orbit U (L*L) := by
  rw [orbit,orbit,Matrix.mul_assoc (U*L) Uᴴ,←Matrix.mul_assoc Uᴴ,
    ←Matrix.mul_assoc Uᴴ,show Uᴴ*U=1 from p.1,one_mul]
  simp only [Matrix.mul_assoc]

lemma weighted_square (ρ : State μ) (A : Op μ) :
    matHsNorm (A*ρ.eval sqrt)^2 = avg ρ (Aᴴ*A) := by
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,ρ.sqrt_hermitian.eq,
    ← Matrix.mul_assoc,trace_mul_comm _ (ρ.eval sqrt),←Matrix.mul_assoc,←Matrix.mul_assoc,
    ρ.sqrt_square,avg,State.mean,Matrix.mul_assoc]

lemma comm_square (ρ : State μ) (h : L.IsHermitian) {U : Op μ}
    (p : U ∈ unitary _) (q : U.IsHermitian) :
    avg ρ ((orbit U L-L)*(orbit U L-L)) = matHsNorm ((L*U-U*L)*ρ.eval sqrt)^2 := by
  have u : U*U=1 := by
    have r : Uᴴ*U=1 := p.1
    rwa [q.eq] at r
  have a : U * (orbit U L-L) = L*U-U*L := by
    rw [orbit,q.eq,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,u,one_mul]
  rw [←a,weighted_square,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Uᴴ U,show Uᴴ*U=1 from p.1,mul_one,((orbit_real h U).sub h).eq]

lemma variance_input (ρ : State μ) (h : L.IsHermitian)
    (U : α → Op μ) (q : ∀ i, U i ∈ unitary _) (j : ∀ i, (U i).IsHermitian)
    (b : ∀ i, matHsNorm ((L*U i-U i*L)*ρ.eval sqrt) ≤ δ) :
    ∑ i, avg ρ ((orbit (U i) L-L)*(orbit (U i) L-L)) ≤ (Fintype.card α:ℝ)*δ^2 := by
  apply le_trans (b := ∑ _ : α, δ^2)
  · apply sum_le_sum
    intro i _
    rw [comm_square ρ h (q i) (j i)]
    exact pow_le_pow_left₀ (matHsNorm_nonneg _) (b i) _
  simp

end Equilibrium
end Gibbs
