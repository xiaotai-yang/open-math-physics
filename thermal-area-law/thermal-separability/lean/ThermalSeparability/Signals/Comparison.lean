import ThermalSeparability.Signals.SmallTime

/-! Scalar tests on the two output labels. The scale q is a small
exponential. A time window q² suffices because the locality errors
are chosen of order q⁴. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

variable {B q T : ℝ} {M : Op (I × J)}

def ShortRotations (ρ : State X) (L : I → Op X) (R : J → Op X) (q B : ℝ) :=
  ∃ c : ℝ → ℝ, Budget c B ∧ ∀ t : ℝ, |t| ≤ q^2 →
    ∃ U V : Op X, U ∈ unitaryGroup _ ℂ ∧ V ∈ unitaryGroup _ ℂ ∧
      (∀ i, Commute (L i) V) ∧ (∀ j, Commute U (R j)) ∧
      matHsNorm ((cp ρ (axis t)-V*U)*ρ.eval sqrt)^2 ≤ q^4*c t ∧
      matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U)^2 ≤ q^4*B

structure Tests (ρ : State X) (L L' : I → Op X) (R R' : J → Op X) (q B T : ℝ) : Prop where
  faithful : ρ.Faithful
  left_local : Iso L'
  left_stationary : Stationary ρ L
  right_local : Iso R'
  right_global : Iso R
  right_stationary : Stationary ρ R
  left_error : size ρ (L-L') ≤ B*q^4
  right_error : size ρ (R-R') ≤ B*q^4
  exchange : ∀ t : ℝ, |t| ≤ T+1 → Exchange ρ L' (forward ρ t R) (B*q^4)
  short : ShortRotations ρ L' R' q B
  cost : 1 ≤ B
  time : 1 ≤ T
  pos : 0 < q
  small : q ≤ 1
  tail : exp (-T) ≤ q

namespace Tests
variable (k : Tests ρ L L' R R' q B T)
include k

theorem real_axis (h : HermTest M) (t : ℝ) (ht : |t| ≤ T+1) :
    ‖test ρ L' R M (axis t) -
      (labelState ρ (k.left_local.lr (k.right_global.forward k.faithful t))).mean M‖ ≤
    4*B*q^4 := by
  apply (compare_cross k.faithful k.left_local k.right_global h t).trans
  exact (reorder k.left_stationary k.left_local (k.right_global.forward k.faithful t)
    (k.exchange t ht)).trans (by linarith only [k.left_error])

theorem imag (h : HermTest M) (t : ℝ) (ht : |t| ≤ T+1) :
    |(test ρ L' R M (axis t)).im| ≤ 4*B*q^4 := by
  let σ := labelState ρ (k.left_local.lr (k.right_global.forward k.faithful t))
  have a := (Complex.abs_im_le_norm _).trans (k.real_axis h t ht)
  have he : (σ.mean M).im = 0 := by rw [←mean_real σ h.1,Complex.ofReal_im]
  rwa [Complex.sub_im,he,sub_zero] at a

theorem edge (h : HermTest M) :
    (blur (q^2) (test ρ L' R M) 0).re ≤ ‖ptRight M‖ + 16*B*q := by
  have hp := k.pos
  have hb := k.cost
  have hq := k.small
  have e := blurred (test_diff k.faithful L' R M) (test_uniform _ _ _ _) (pow_pos hp 2)
    (pow_le_one₀ hp.le hq) (show 0 ≤ 4*B*q^4 by positivity) k.time
    (test_left k.faithful k.left_local k.right_global h.2)
    (test_right k.faithful k.left_local k.right_stationary M) (k.imag h)
  rw [show 4*B*q^4/q^2 = 4*B*q^2 by field_simp] at e
  linarith only [e,k.tail,mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hq (by decide : (2:ℕ) ≠ 0))
    (zero_le_one.trans hb),mul_le_mul_of_nonneg_right hb hp.le]

theorem near [Nonempty I] [Nonempty J] (h : HermTest M) :
    ((labelState ρ (k.left_local.lr k.right_local)).mean M).re ≤
      (blur (q^2) (test ρ L' R M) 0).re + 12*B*q := by
  obtain ⟨c,hc,he⟩ := k.short
  have hp := k.pos
  have hb := k.cost
  have hq := k.small
  have hm (t : ℝ) (ht : |t| ≤ q^2) :
      ((labelState ρ (k.left_local.lr k.right_local)).mean M).re ≤
        (test ρ L' R M (axis t)).re + 10*B*q + q^3*c t := by
    obtain ⟨U,V,hu,hv,lc,rc,ha,hb'⟩ := he _ ht
    have ht' : |t| ≤ T+1 := ht.trans ((pow_le_one₀ hp.le hq).trans (by linarith [k.time]))
    have h₀ := (Complex.abs_re_le_norm _).trans (k.real_axis h t ht')
    rw [Complex.sub_re] at h₀
    let σ := labelState ρ (k.left_local.lr (k.right_global.forward k.faithful t))
    let τ := labelState ρ (k.left_local.lr k.right_local)
    have h₁ := (dist₁.mean τ σ h.2).trans_eq (dist₁.symm _ _)
    unfold σ τ at h₁
    rw [dist₁,label_mat,label_mat] at h₁
    have h₂ := h₁.trans (short_record k.faithful k.left_local k.right_global k.right_local
      k.right_stationary U V hu hv lc rc t)
    have a := sq_nonneg (matHsNorm ((cp ρ (axis t)-V*U)*ρ.eval sqrt)-q)
    have b := sq_nonneg (matHsNorm (U*ρ.eval sqrt-ρ.eval sqrt*U)-q)
    have hc : q^2 ≤ B*q^2 := le_mul_of_one_le_left (by positivity) hb
    have hq' : B*q^4 ≤ B*q^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hq (by decide)) (zero_le_one.trans hb)
    have hq'' : B*q^4 ≤ B*q := hq'.trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hq (by decide)) (zero_le_one.trans hb))
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₀).1 hp.le,
      mul_le_mul_of_nonneg_left h₂ hp.le,a,b,ha,hb',hc,hq',sq_nonneg q,
      mul_le_mul_of_nonneg_left hq'' hp.le,mul_le_mul_of_nonneg_left k.right_error hp.le]
  have he' := blur_lower (test_diff k.faithful L' R M) (pow_pos hp 2) hc
    (by positivity : 0 ≤ q^3) hm
  rw [show q^3*B/(2*q^2) = B*q/2 by field_simp] at he'
  linarith [mul_pos (zero_lt_one.trans_le hb) hp]

theorem signed_tests [Nonempty I] [Nonempty J] :
    SignedTests (labelState ρ (k.left_local.lr k.right_local)) (28*B*q) := by
  intro M h
  linarith only [k.near h,k.edge h]

end Tests
end ThermalSeparability.Columns
