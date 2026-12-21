import JointAreaLaws.Links.Cost
import JointAreaLaws.Device.Variational

/-! Inserting one mediator. The relative-entropy budget includes
the full marginal entropy of the new path, even when its ends
are correlated with all the other paths. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Lower
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

def pathTax (n : ℕ) (ε t : ℝ) :=
  2*((n:ℝ)+1)*exp (-(t*ε/2/((n:ℝ)+1)))

def charge (n : ℕ) (w ε t r : ℝ) :=
  24*ε*t*|w| + 48*ε^2*r + pathTax n ε t

namespace Ends
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  {F : Ends X} {n : ℕ} (G : Line n) {w ε t r : ℝ}
  {D : Energy X} {E : Energy (X × PathBits n)} {M : Op X}

theorem cost_log (h : F.Near M r) (ht : 0 ≤ t)
    (hu : Line.error n w ≤ ε) (he : ε ≤ 1/4)
    (hD : D.mat = M + (t:ℂ) • F.target w)
    (hE : E.mat = M ⊗ₖ (1:Op (PathBits n)) + (t:ℂ) • F.wire G w) :
    -log E.Z ≤ -log D.Z + (48*ε^2*r + t*(G.shift w + 8*ε*|w|)) := by
  apply Device.compress_free _ (F.isometry G w)
  intro v
  have ha := h.cost G hu v
  have hb := to_form (F.compression_bound G hu he) v
  rw [form_add,form_scale,form_one] at hb
  rw [← Core.form_pull,hE,hD,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,form_add,form_scale,form_add,form_scale]
  linarith [mul_le_mul_of_nonneg_left hb ht]

omit [Nonempty X] in
theorem mean_lower (ρ : State (X × PathBits n)) (ht : 0 ≤ t)
    (hu : Line.error n w ≤ ε) (he : ε ≤ 1/4)
    (hD : D.mat = M + (t:ℂ) • F.target w)
    (hE : E.mat = M ⊗ₖ (1:Op (PathBits n)) + (t:ℂ) • F.wire G w) :
    ((left ρ).mean D.mat).re + t*ε*((right ρ).mean G.D.H.mat).re +
      t*(G.shift w-16*ε*|w|) ≤ (ρ.mean E.mat).re := by
  have hk := mean_mono ρ (to_form (F.lower_bound G hu he))
  rw [State.mean_add,← left_mean,State.mean_add,State.mean_smul,State.mean_smul,State.mean_one,
    mul_one,← right_mean,Complex.add_re,Complex.add_re,
    Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re] at hk
  rw [hD,hE,State.mean_add,State.mean_smul,State.mean_add,← left_mean,
    State.mean_smul]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  linarith [mul_le_mul_of_nonneg_left hk ht]

omit [Nonempty X] in
theorem paid (ρ : State (X × PathBits n)) (ht : 0 ≤ t) (he : 0 ≤ ε) :
    2*S (right ρ) ≤ t*ε*((right ρ).mean G.D.H.mat).re + pathTax n ε t := by
  obtain ⟨R,hR,hz⟩ := energy_Z G.toPair (t := t*ε/2) (by positivity)
  have ha := Decode.entropy_upper (right ρ) R
  rw [hR,State.mean_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ha
  unfold pathTax Line.D
  linarith

theorem one_wire (h : F.Near M r) (ht : 0 ≤ t)
    (hu : Line.error n w ≤ ε) (he : ε ≤ 1/4)
    (hD : D.mat = M + (t:ℂ) • F.target w)
    (hE : E.mat = M ⊗ₖ (1:Op (PathBits n)) + (t:ℂ) • F.wire G w)
    (ρ : State (X × PathBits n)) :
    (left ρ).entropy D.gibbs + S (right ρ) ≤ ρ.entropy E.gibbs + charge n w ε t r := by
  have hl := cost_log G h ht hu he hD hE
  have hm := mean_lower G ρ ht hu he hD hE
  have hp := paid G ρ ht ((Line.error_nn _ _).trans hu)
  have hs := subadditivity ρ
  rw [Energy.entropy_formula,Energy.entropy_formula,charge]
  unfold S at *
  linarith

end Ends
end JointAreaLaws.Wire
