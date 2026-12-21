import ThermalSeparability.Repetition.Selection
import ThermalSeparability.Quantum.Approximation

/-! Information cost of conditioning on successes of a weak test. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

/-- Operator domination by exp(c) times a product bounds the information. -/
theorem info_cost (ρ : State (A × B)) (α : State A) (β : State B)
    (hr : ρ.mat.PosDef) (ha : α.mat.PosDef) (hb : β.mat.PosDef)
    {c : ℝ} (h : ρ.mat ≤ (exp c:ℂ) • (α.prod β).mat) : mutualInfo ρ ≤ c := by
  letI := nonempty_state α
  letI := nonempty_state β
  let P := (exp c : ℂ) • α.mat
  have hp : P.PosDef := posDef_smul_real ha (exp_pos c)
  have he : ρ.mat ≤ matKron P β.mat := by
    unfold P
    rw [matKron_smul_left]
    rw [State.prod_mat] at h
    exact h
  have hs := op_monotone_log hr (matKron_posDef hp hb) he
  rw [matKron_hermFn_log hp hb] at hs
  have ht := mi_of_product_bound ρ ρ hp hb ((spectral_eval ρ log).trans_le hs)
  have hc : P.trace.re = exp c := by
    rw [show P = _ from rfl,trace_smul,State.trace_mat,smul_eq_mul,mul_one,Complex.ofReal_re]
  simpa [hc,State.entropy_self] using ht

def post (X : Op (A × B)) (G : Op A) : Op B := matPtrace1 (X * fstOp A B G)

theorem post_trace (X : Op (A × B)) (G : Op A) (Z : Op B) :
    trace (post X G * Z) = trace (X * (G ⊗ₖ Z)) := by
  rw [post,← trace_mul_matKron_right,Matrix.mul_assoc]
  change trace (X * (fstOp A B G * (1 ⊗ₖ Z))) = _
  rw [← snd_eq,fst_snd]

theorem post_mass (ρ : State (A × B)) (G : Op A) :
    (post ρ.mat G).trace = (left ρ).mean G := by
  rw [← mul_one (post _ _),post_trace,left_mean]
  rfl

theorem post_pos {X : Op (A × B)} {G : Op A} (hX : X.PosSemidef) (hG : G.PosSemidef) :
    (post X G).PosSemidef := by
  apply psd_of_pairings
  intro Q hQ
  rw [post_trace]
  obtain ⟨K,hK⟩ := psd_gram (hG.kronecker hQ)
  rw [← hK,←Matrix.mul_assoc,trace_mul_cycle]
  exact (hX.mul_mul_conjTranspose_same _).trace_nonneg

theorem post_mono (X : Op (A × B)) (hx : X.PosSemidef)
    {G H : Op A} (h : G ≤ H) : post X G ≤ post X H := by
  have h' := post_pos hx (Matrix.le_iff.mp h)
  rw [post,map_sub,Matrix.mul_sub,ptr_sub] at h'
  exact Matrix.le_iff.mpr h'

theorem post_scale (ρ : State (A × B)) (x : ℝ) :
    post ρ.mat ((x:ℂ) • 1) = (x:ℂ) • (right ρ).mat := by
  rw [post,map_smul,map_one,Matrix.mul_smul,mul_one,matPtrace1_smul,right_mat]

omit [DecidableEq A] in
theorem scale_order {X Y : Op A} (h : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) :
    (c:ℂ) • X ≤ (c:ℂ) • Y := by
  have e := posSemidef_smul_nonneg (Matrix.le_iff.mp h) hc
  rw [smul_sub] at e
  exact Matrix.le_iff.mpr e

omit [DecidableEq A] in
theorem scale_mono {X : Op A} (hx : X.PosSemidef) {a b : ℝ} (h : a ≤ b) :
    (a:ℂ) • X ≤ (b:ℂ) • X := by
  have e := posSemidef_smul_nonneg hx (sub_nonneg.mpr h)
  rw [Complex.ofReal_sub,sub_smul] at e
  exact Matrix.le_iff.mpr e

omit [Fintype A] [DecidableEq A] in
theorem pd_of_lower {X Y : Op A} (hy : Y.PosDef) (h : Y ≤ X) : X.PosDef := by
  have ht := hy.add_posSemidef (Matrix.le_iff.mp h)
  rwa [add_sub_cancel] at ht

theorem postselect (ρ : State (A × B)) (hr : ρ.mat.PosDef)
    (σ : State B) {c t z : ℝ} (hρ : (right ρ).mat ≤ (exp c : ℂ) • σ.mat)
    {G : Op A} (hl : (exp (-t-z):ℂ) • (1 : Op A) ≤ G)
    (hu : G ≤ (exp (t-z):ℂ) • (1 : Op A)) :
    ∃ ν : State B, ν.mat.PosDef ∧ ν.mat ≤ (exp (c+2*t):ℂ) • σ.mat ∧
      ∀ T : Op B, ρ.mean (G ⊗ₖ T) = ((left ρ).mean G).re * ν.mean T := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  have hp : (right ρ).mat.PosDef := by rw [right_mat];exact posDef_matPtrace1 hr
  let P := post ρ.mat G
  have ha : (exp (-t-z):ℂ) • (right ρ).mat ≤ P := by
    rw [←post_scale]; exact post_mono _ ρ.psd hl
  have hb : P ≤ (exp (t-z+c):ℂ) • σ.mat := by
    rw [exp_add,Complex.ofReal_mul,←smul_smul]
    refine le_trans ?_ (scale_order hρ (exp_pos (t-z)).le)
    rw [←post_scale]
    exact post_mono _ ρ.psd hu
  have hpd : P.PosDef := pd_of_lower (posDef_smul_real hp (exp_pos _)) ha
  have hmass : exp (-t-z) ≤ P.trace.re := by
    have h := trace_mono_re ha
    rwa [trace_smul, State.trace_mat,smul_eq_mul,mul_one,Complex.ofReal_re] at h
  have hpos := (exp_pos _).trans_le hmass
  have htrace : (P.trace.re:ℂ) = P.trace := trace_real hpd.1
  have ht : (((P.trace.re⁻¹:ℝ):ℂ) • P).trace = 1 := by
    rw [trace_smul,smul_eq_mul,Complex.ofReal_inv,htrace,inv_mul_cancel₀]
    rw [←htrace];exact Complex.ofReal_ne_zero.mpr hpos.ne'
  let ν := State.ofMatrix _ (posSemidef_smul_nonneg hpd.posSemidef (inv_pos.mpr hpos).le) ht
  have he : ν.mat = ((P.trace.re⁻¹:ℝ):ℂ) • P := State.ofMatrix_mat _ _ _
  refine ⟨ν, by rw [he]; exact posDef_smul_real hpd (by positivity),?_,?_⟩
  · rw [he]
    apply (scale_order hb (inv_pos.mpr hpos).le).trans
    rw [smul_smul,← Complex.ofReal_mul]
    apply scale_mono σ.psd
    rw [inv_mul_le_iff₀ hpos]
    exact le_trans (le_of_eq (by rw [←exp_add];congr 1;ring))
      (mul_le_mul_of_nonneg_right hmass (exp_pos _).le)
  · intro T
    rw [State.mean,←post_trace,←post_mass,State.mean,he,Matrix.smul_mul,trace_smul,
      smul_eq_mul,←mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hpos.ne',Complex.ofReal_one,one_mul]

end ThermalSeparability.Repetition
