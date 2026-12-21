import JointAreaLaws.Wire.Square

/-! The normalized conditional state changes the overlap with every
other such state by only a second-order amount. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Lower
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] [DecidableEq X] {g : ℝ} {D : Gapped X g} {A B : Op X}
  {u v : X → ℂ} {ε : ℝ}

def normalizer (u : X → ℂ) := (√(1+mass u))⁻¹
def trial (D : Gapped X g) (u : X → ℂ) := (normalizer u:ℂ) • (D.Ω-u)

omit [DecidableEq X] in
theorem normalizer_range (u : X → ℂ) : 0 ≤ normalizer u ∧ normalizer u ≤ 1 ∧
    1 - normalizer u ≤ mass u := by
  have hp := mass_nn u
  have hs : 1 ≤ √(1+mass u) := one_le_sqrt.mpr (by linarith)
  have he : 0 < √(1+mass u) := by linarith
  rw [normalizer]
  refine ⟨by positivity,inv_le_one_of_one_le₀ hs,?_⟩
  rw [sub_le_comm,← one_div,le_div_iff₀ he]
  have h := Real.sq_sqrt (show 0 ≤ 1+mass u by positivity)
  nlinarith

namespace Response
variable (h : Response D A u)
include h

theorem trial_unit : mass (trial D u) = 1 := by
  have ht := mass_nn u
  rw [trial,mass_scale,h.trial_mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    normalizer,inv_pow,sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem trial_upper (ha : g*‖A‖ ≤ ε) (he : ε ≤ 1) :
    form (D.H.mat+A) (trial D u) ≤ -form D.H.mat u + 2*ε*(g*‖A‖^2) := by
  have ht := h.trial_unit
  rw [trial,mass_scale] at ht
  rw [trial,form_scalar]
  refine (mul_le_mul_of_nonneg_left (h.upper ha he) (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,ht,mul_one]

theorem trial_overlap (k : Response D B v) (ha : g*‖A‖ ≤ ε) (hb : g*‖B‖ ≤ ε) :
    ‖pair (trial D u) (trial D v) - 1‖ ≤ 3*ε^2 := by
  have hu := h.size.trans ha
  have hv := k.size.trans hb
  obtain ⟨hu₀,hu₁,hu₂⟩ := normalizer_range u
  obtain ⟨hv₀,hv₁,hv₂⟩ := normalizer_range v
  have h₁ : mass u ≤ ε^2 := (len_sq _).symm.trans_le (pow_le_pow_left₀ (len_nn _) hu 2)
  have h₂ : mass v ≤ ε^2 := (len_sq _).symm.trans_le (pow_le_pow_left₀ (len_nn _) hv 2)
  have he := (pair_cauchy u v).trans (mul_le_mul hu hv (len_nn _) ((len_nn _).trans hu))
  have hl : pair u D.Ω = 0 := by rw [pair_flip,h.orth,star_zero]
  let t := normalizer u * normalizer v
  have ht : 0 ≤ t := mul_nonneg hu₀ hv₀
  have ht' : t ≤ 1 := mul_le_one₀ hu₁ hv₀ hv₁
  have ht'' : 1-t ≤ 2*ε^2 := by unfold t;nlinarith
  have hh : pair (trial D u) (trial D v) - 1 = ((t-1:ℝ):ℂ) + (t:ℂ) * pair u v := by
    rw [trial,trial,pair_smul,pair_smul',pair_sub,pair_sub',pair_sub',hl,k.orth,
      show pair D.Ω D.Ω = 1 from D.normal,Complex.star_def,Complex.conj_ofReal]
    unfold t;push_cast;ring
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : t-1 ≤ 0)]
  linarith [mul_le_of_le_one_left (norm_nonneg (pair u v)) ht']

end Response
end JointAreaLaws.Wire
