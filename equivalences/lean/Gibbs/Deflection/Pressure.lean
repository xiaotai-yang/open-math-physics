import Gibbs.Deflection.Budget
import Gibbs.Response.Comparison

/-! # A static variational comparison with the Gibbs state of the tilt -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}
variable {Z U V : Op H.Space} {τ ω : State H.Space} {a b' x y : ℝ}

open Rotation

theorem bound {K : Energy H.Space} (q : 0 ≤ c)
    (r : K.mat = H.energy.mat - (c:ℂ) • U) (h : Budget H K.gibbs U x) :
    total H K.gibbs ≤ 12 * factor * c^2 * x := by
  obtain ⟨f,v,w⟩ := h
  rw [total,Rows.patch_full,Fintype.sum_prod_type]
  have g (i : H.sites) : (∑ j, energy H.energy (onsite H.sites (i,j)) (K.gibbs.eval sqrt)) ≤
      12 * factor * c^2 * (f i.val)^2 := by
    apply (sum_le_sum (s:=univ) fun j _ => gibbs (onsite_hermitian H.sites (i,j)) r q (v i j)).trans_eq
    rw [sum_const,card_univ,show Fintype.card Axis = 3 by rfl,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  apply (sum_le_sum (s:=univ) fun i _ => g i).trans
  rw [←Finset.mul_sum,sum_coe_sort H.sites (fun i => f i ^2)]
  have := factor_nn
  exact mul_le_mul_of_nonneg_left w (by positivity)

lemma tilt (D : Energy μ) (h : B.IsHermitian) (t : ℝ) :
    ∃ K : Energy μ, K.mat = D.mat - (t:ℂ) • B := by
  have b : (D.mat - (t:ℂ) • B).IsHermitian :=
    D.hermitian.sub (h.smul (Complex.conj_ofReal _))
  exact ⟨_,Energy.ofHermitian_mat _ b⟩

lemma charge [Nonempty μ] (p : K.mat = D.mat - (t:ℂ) • B) (σ : State μ) :
    t*(wt σ B - wt K.gibbs B) ≤ σ.entropy D.gibbs := by
  have e : D.mat-K.mat = (t:ℂ) • B := by rw [p,sub_sub_cancel]
  have i := K.entropy_difference D σ
  have j := K.entropy_gibbs D
  rw [e,State.mean_smul,Complex.re_ofReal_mul] at i j
  unfold wt
  linarith only [i,j,σ.entropy_nonneg _ K.faithful,K.gibbs.entropy_nonneg _ D.faithful]

lemma response (g : GapAt H.sampler H.target γ) (p : 0 < γ)
    (q : 0 < ε) (v : ε ≤ 1) (e : total H τ ≤ γ*ε^2) (A : Op H.Space) :
    wt τ A ≤ wt H.target A + 6*ε*‖A‖ := by
  obtain ⟨z,k⟩ := poincare g (τ.eval sqrt)
  have u := le_of_sq_le_sq (le_of_mul_le_mul_left (k.trans e) p) q.le
  have y := (Complex.re_le_norm _).trans (aligned u v A)
  rw [Complex.sub_re] at y
  exact sub_le_iff_le_add'.mp y

end Gibbs.Deflection
