import Gibbs.Detector.Selection
import Gibbs.Quantum.Dual

/-! # Residual interactions controlled in the quadratic form of local penalties

The two test matrices need not be related or commute with the state.
This permits different factors on the two sides of a filtered term.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

variable {L N R T X Y : Op μ} {ε δ c u : ℝ}
open Gibbs.Detector


def avg (ρ : State μ) (A : Op μ) := (ρ.mean A).re

lemma avg_pos (ρ : State μ) (h : A.PosSemidef) : 0 ≤ avg ρ A :=
  (Complex.nonneg_iff.mp (ρ.mean_nonneg h)).1

@[simp] lemma avg_one (ρ : State μ) : avg ρ 1 = 1 := by simp [avg]
@[simp] lemma avg_zero (ρ : State μ) : avg ρ 0 = 0 := by simp [avg]
lemma avg_add (ρ : State μ) (A B : Op μ) : avg ρ (A+B) = avg ρ A + avg ρ B := by simp [avg]
lemma avg_sub (ρ : State μ) (A B : Op μ) : avg ρ (A-B) = avg ρ A - avg ρ B := by
  simp [avg,State.mean_diff]
lemma avg_scale (ρ : State μ) (t : ℝ) (A : Op μ) : avg ρ ((t:ℂ) • A) = t*avg ρ A := by
  simp only [avg,State.mean_smul,Complex.re_ofReal_mul]
lemma avg_sum {ι : Type*} (ρ : State μ) (s : Finset ι) (A : ι → Op μ) :
    avg ρ (∑ i ∈ s, A i) = ∑ i ∈ s, avg ρ (A i) := by
  simp only [avg,←State.meanMap_apply,map_sum,Complex.re_sum]

lemma avg_mono (ρ : State μ) (h : (B-A).PosSemidef) : avg ρ A ≤ avg ρ B := by
  simpa only [avg_sub,sub_nonneg] using avg_pos ρ h

def charge (ρ : State μ) (H X : Op μ) := avg ρ (Xᴴ * (1+H) * X)

lemma charge_nn (ρ : State μ) (h : H.PosSemidef) (X : Op μ) : 0 ≤ charge ρ H X :=
  avg_pos _ ((PosSemidef.one.add h).conjTranspose_mul_mul_same _)

lemma charge_mono (ρ : State μ) (h : (G-H).PosSemidef) (X : Op μ) :
    charge ρ H X ≤ charge ρ G X := by
  apply avg_mono
  rw [←Matrix.sub_mul,←Matrix.mul_sub,add_sub_add_left_eq_sub]
  exact h.conjTranspose_mul_mul_same _

lemma charge_eq (ρ : State μ) (H X : Op μ) :
    charge ρ H X = amp ρ X ^ 2 + avg ρ (Xᴴ*H*X) := by
  rw [charge,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,avg_add,amp_sq];rfl

lemma amp_charge (ρ : State μ) (h : H.PosSemidef) (X : Op μ) :
    amp ρ X ^ 2 ≤ charge ρ H X := by
  rw [charge_eq]
  exact le_add_of_nonneg_right (avg_pos _ (h.conjTranspose_mul_mul_same _))

def Relative (H R : Op μ) (ε : ℝ) :=
  ∀ (ρ : State μ) (X Y : Op μ),
    ‖ρ.mean (Xᴴ*R*Y)‖ ≤ ε*(charge ρ H X + charge ρ H Y)

lemma Relative.direct (r : Relative H R ε) (ρ : State μ) :
    |avg ρ R| ≤ 2*ε*(1+avg ρ H) := by
  have h := r ρ 1 1
  rw [charge,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,
    avg_add,avg_one] at h
  exact (Complex.abs_re_le_norm _).trans (h.trans_eq (by ring))

lemma Relative.up (r : Relative H R ε) (z : 0 ≤ ε) (p : (G-H).PosSemidef) :
    Relative G R ε := fun ρ X Y => (r _ _ _).trans
  (mul_le_mul_of_nonneg_left (add_le_add (charge_mono ρ p X) (charge_mono ρ p Y)) z)

lemma Relative.mono (r : Relative H R ε) (h : H.PosSemidef) (e : ε ≤ δ) :
    Relative H R δ := fun ρ X Y => (r _ _ _).trans
  (mul_le_mul_of_nonneg_right e (add_nonneg (charge_nn ρ h X) (charge_nn ρ h Y)))

lemma Relative.add (r : Relative H R ε) (u : Relative H T δ) :
    Relative H (R+T) (ε+δ) := by
  intro ρ X Y
  rw [Matrix.mul_add,Matrix.add_mul,State.mean_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (r _ _ _) (u _ _ _))

lemma cauchy_mid (ρ : State μ) (X R Y : Op μ) :
    ‖ρ.mean (Xᴴ*R*Y)‖ ≤ ‖R‖ * (amp ρ X * amp ρ Y) := by
  rw [Matrix.mul_assoc,mul_left_comm]
  exact (cauchy ρ X _).trans (mul_le_mul_of_nonneg_left (amp_mul ρ R Y) (nn _ _))

lemma relative_norm (h : H.PosSemidef) (m : ‖R‖ ≤ ε) : Relative H R ε := by
  intro ρ X Y
  refine (cauchy_mid ρ X R Y).trans (mul_le_mul m ?_ (mul_nonneg (nn _ _) (nn _ _))
    (le_trans (norm_nonneg _) m))
  refine le_trans ?_ (add_le_add (amp_charge ρ h X) (amp_charge ρ h Y))
  nlinarith [sq_nonneg (amp ρ X - amp ρ Y)]

end Chiral
end Magnets
