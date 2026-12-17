import Magnets.Four.Response
import Magnets.SpinTime.Uniform

/-! # The signed two-spin function on the thermal circle -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
variable {a : Aligned D R J E j s} {i l : Λ} {b δ : ℝ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (H : Energy κ)

lemma av_gibbs (Y : Op κ) : av H.Z (H.power (-1)*Y) = (H.gibbs.mean Y).re := by
  rw [av,value,← mean_power,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,mul_comm,mul_div_cancel_right₀ _ H.Z_pos.ne']

lemma av_unit : av H.Z (H.power (-1)) = 1 := by
  simpa only [mul_one,State.mean_one,Complex.one_re] using av_gibbs H 1

lemma av_pair (X Y : Op κ) (e : u+v = 1) :
    av H.Z (H.power (-u)*X*H.power (-v)*Y) = (H.gibbs.mean (H.slide v X * Y)).re := by
  rw [← av_gibbs,Energy.slide,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Energy.power_mul,show -1+v = -u by linarith]

end

def corr (D : Energy (Bits Λ)) (s : Site 2 → ℝ) (x y : Λ) (t : ℝ) :=
  g D.Z s (D.power (-(1-t))) (D.power (-t)) x y

lemma corr_eq (x y : Λ) (e : u+v = 1) :
    g D.Z s (D.power (-u)) (D.power (-v)) x y = corr D s x y v := by
  rw [corr,show 1-v=u by linarith]

namespace Aligned
variable (a : Aligned D R J E j s)
include a

lemma corr_spin (x y : Λ) (t : ℝ) :
    2*corr D s x y t = (s x.val*s y.val)*
      (D.gibbs.mean (D.slide t (onsite Λ (x,2)) * onsite Λ (y,2))).re := by
  have m := fixed_mat a.toIsotropic
  rw [corr,← zz (m.power _) (m.power _),pole,pole,basis,basis]
  simp only [Matrix.mul_smul,Matrix.smul_mul,av_smul]
  rw [av_pair _ _ _ (show (1-t)+t=1 by ring)]
  ring

lemma corr_pos (x y : Λ) (h : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ corr D s x y t := by
  apply g_nonneg (a.layer (sub_nonneg.mpr h.2)) (a.layer h.1)
  rw [Energy.power_mul,show -(1-t)+ -t = -1 by ring,av_unit]

lemma corr_le (x y : Λ) (t : ℝ) :
    |corr D s x y t| ≤ ‖D.gibbs.mean (D.slide t (onsite Λ (x,2)) * onsite Λ (y,2))‖ := by
  have e := congrArg abs (a.corr_spin x y t)
  rw [abs_mul,abs_mul,abs_mul] at e
  have u (i : Site 2) : |s i| = 1 := by rcases (a.signs i).cases with m|m <;> simp [m]
  rw [u,u,one_mul,one_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
  linarith only [e,abs_nonneg (corr D s x y t),Complex.abs_re_le_norm
    (D.gibbs.mean (D.slide t (onsite Λ (x,2)) * onsite Λ (y,2)))]

end Aligned
end Magnets.Lee
