import Gibbs.Resolvent.Filter

/-! # Filtering a local comparison leaves a small positive error -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}


lemma complement (k : K.PosSemidef) (p : 0 ≤ b) :
    (1-low K b).PosSemidef := by
  let U := low K b
  have h : Uᴴ = U := (pos k p).isHermitian.eq
  have j := (k.smul (show 0 ≤ (b:ℂ) from Complex.nonneg_iff.mpr ⟨p,rfl⟩)).mul_mul_conjTranspose_same U
  have w := (posSemidef_conjTranspose_mul_self (1-U)).add j
  have t : U * ((b:ℂ) • K) = 1-U := by
    rw [Matrix.mul_smul]
    exact eq_sub_of_add_eq' (filter_eq k p)
  rw [conjTranspose_sub,conjTranspose_one,h,t,Matrix.mul_sub,mul_one,sub_add_cancel] at w
  exact w

lemma bound (k : K.PosSemidef) (p : 0 ≤ b) : ‖low K b‖ ≤ 1 :=
  from_positive (pos k p) (complement k p)

lemma cost (k : K.PosSemidef) (q : 0 ≤ t) (a₀ : 0 ≤ a) (v : a*t = b)
    (h : Cap (D-(b:ℂ) • K) a) : Cap (low K t * D * low K t) a := by
  have m : ((a:ℂ) • (1+(t:ℂ) • K) - D).PosSemidef := by
    rw [smul_add,smul_smul,←Complex.ofReal_mul,v]
    unfold Cap at h
    rwa [show (a:ℂ) • (1:Op μ) + (b:ℂ) • K - D = (a:ℂ) • (1:Op μ) - (D - (b:ℂ) • K) by abel]
  have e := m.mul_mul_conjTranspose_same (low K t)
  rw [(pos k q).isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    left k q,Matrix.smul_mul,one_mul] at e
  have y := ((complement k q).smul
    (show 0 ≤ (a:ℂ) from Complex.nonneg_iff.mpr ⟨a₀,rfl⟩)).add e
  rwa [smul_sub,sub_add_sub_cancel] at y

end Gibbs.Resolvent
