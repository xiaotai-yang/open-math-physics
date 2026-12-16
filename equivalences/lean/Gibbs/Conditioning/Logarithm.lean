import Gibbs.Conditioning.Estimate
import Gibbs.CKG.Basis
import Gibbs.Quantum.Pressure

/-!
# Taking the logarithm of a conditioned Gibbs state

Work with unnormalized weights. The scalar partition function then cancels
before estimating either the commutator or the probability of the effect.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Energy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def reverse : Energy ι := ⟨D.U,D.unit,fun i => -D.E i⟩

@[simp] lemma reverse_mat : D.reverse.mat = -D.mat := by
  simp [reverse,mat]
  rw [← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg]

@[simp] lemma reverse_power (s : ℝ) : D.reverse.power s = D.power (-s) := by
  simp only [reverse,power,fromBasis,mul_neg,neg_mul]

@[simp] lemma reverse_rotate (t : ℝ) (A : Op ι) : D.reverse.rotate t A = D.rotate (-t) A := by
  apply D.toBasis_injective
  have e := D.reverse.rotate_coord t A
  ext i j : 1
  rw [rotate_coord]
  have g : D.reverse.toBasis = D.toBasis := rfl
  rw [g] at e
  rw [e]
  simp only [reverse,phase,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 2
  ring

lemma power_root : D.power (-(1/2)) = D.root := by
  unfold power root CKG.W CKG.w
  congr 2
  funext i
  rw [show -(1/2:ℝ) * D.E i = -D.E i/2 by ring]

@[simp] lemma reverse_half : D.reverse.power (1/2) = D.root := by
  rw [reverse_power,power_root]

lemma power_positive {B : Op ι} (h : B.PosDef) (s : ℝ) :
    (D.power s * B * D.power s).PosDef := by
  have v : Function.Injective (fun x : ι → ℂ => x ᵥ* D.power s) := by
    intro x y e
    have u := congrArg (fun z => z ᵥ* D.power (-s)) e
    simpa only [vecMul_vecMul,power_mul,add_neg_cancel,power_zero,vecMul_one] using u
  have k := h.mul_mul_conjTranspose_same (B := D.power s) v
  rwa [power_star] at k

def logarithm {A : Op ι} (a : A.PosDef) : Energy ι :=
  ⟨a.1.eigenvectorUnitary,a.1.eigenvectorUnitary.property,fun i => log (a.1.eigenvalues i)⟩

@[simp] lemma logarithm_power {A : Op ι} (a : A.PosDef) : (logarithm a).power 1 = A := by
  simp only [logarithm,power,fromBasis,one_mul,fun i => exp_log (a.eigenvalues_pos i)]
  exact a.1.spectral_theorem.symm

theorem has_sandwich {E : Op ι} (h : E.PosSemidef) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Energy ι, X.Sandwich D.reverse (E + (ε:ℂ) • (1:Op ι)) := by
  have hb : (E + (ε:ℂ) • (1:Op ι)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul (Complex.zero_lt_real.mpr he)).add_posSemidef h
  refine ⟨logarithm (D.reverse.power_positive hb (1/2)),?_⟩
  rw [Sandwich,logarithm_power]

variable [Nonempty ι]

lemma power_gibbs : D.power 1 = (D.reverse.Z:ℂ) • D.reverse.gibbs.mat := by
  have e := D.reverse.root_square
  rw [← power_root,power_mul,reverse_power,show -(-(1/2:ℝ) + -(1/2)) = 1 by norm_num] at e
  exact e

/-- The square-root or KMS pairing with normalization. -/
def symmetric (E O : Op ι) : ℂ := (D.root * E * D.root * O).trace / (D.Z:ℂ)

@[simp] lemma symmetric_one (E : Op ι) : D.symmetric E 1 = D.gibbs.mean E := by
  rw [symmetric,mul_one,trace_mul_cycle,root_square,Matrix.smul_mul,trace_smul,smul_eq_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')]
  rfl

lemma symmetric_reg (E O : Op ι) (ε : ℝ) :
    D.symmetric (E + (ε:ℂ) • (1:Op ι)) O =
      D.symmetric E O + (ε:ℂ) * D.gibbs.mean O := by
  rw [symmetric,symmetric,Matrix.mul_add,Matrix.mul_smul,mul_one,Matrix.add_mul,
    Matrix.smul_mul,root_square,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,add_div, mul_div_assoc,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')]
  rfl

theorem symmetric_eq {X : Energy ι} {B : Op ι} (p : X.Sandwich D.reverse B) (O : Op ι) :
    D.symmetric B O = D.gibbs.mean B * X.reverse.gibbs.mean O := by
  have h := p
  rw [Sandwich,reverse_half, power_gibbs] at h
  conv_rhs => rw [← symmetric_one]
  rw [symmetric,symmetric,h,mul_one, Matrix.smul_mul,trace_smul,trace_smul,
    State.trace_mat,smul_eq_mul,smul_eq_mul,mul_one,State.mean]
  ring

end Gibbs.Energy
