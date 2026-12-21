import JointAreaLaws.Exterior

/-!
The estimate for a layer between two arbitrary exteriors. The hypothesis
is purely algebraic: all terms outside the exteriors are sums of products
on neighboring zones with a bounded total coefficient sum.
-/
noncomputable section
namespace JointAreaLaws.Net
open Matrix Gibbs CkgGap Real Finset
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} {k : ℕ} {W : Fin k → Type}
variable [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)]
  [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (W i)]
  [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)]

def LayerCost (E : Energy (Space ι κ W)) (b : ℝ) : Prop :=
  ∃ (D : Energy ι) (G : Energy κ), LocalSum (E.mat - (exterior W D G).mat) b ∧
    ‖E.mat - (exterior W D G).mat‖ ≤ b

variable {E : Energy (Space ι κ W)} {b : ℝ}

theorem LayerCost.nonneg (h : LayerCost E b) : 0 ≤ b := by
  obtain ⟨D,G,v,_⟩ := h
  exact v.nonneg

theorem LayerCost.step (h : LayerCost E b) (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) :
    ∃ F : ℝ → Op (Space ι κ W), F 0 = 1 ∧ HasDerivAt F ((-z) • E.mat) 0 ∧
      ∀ N : ℕ, 0 < N → Bound (F (N:ℝ)⁻¹) (z.re/N) ((log E.Z * z.re + 2*b*‖z‖)/N) := by
  obtain ⟨D,G,v,hb⟩ := h
  let K := exterior W D G
  obtain ⟨F,h0,hd,hf⟩ := v.step z
  refine ⟨fun t : ℝ => heat K (t*z) * F t, by simp [h0],?_,?_⟩
  · have h := (heat_derivative K z).mul hd
    simp only [Complex.ofReal_zero,zero_mul,heat_zero,h0,mul_one,one_mul,← smul_add] at h
    rw [show K.mat + (E.mat - (exterior W D G).mat) = E.mat from add_sub_cancel _ _] at h
    exact h
  · intro N hn
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hr : (((↑((N:ℝ)⁻¹)) : ℂ) * z).re = z.re/N := by
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_inv_mul]
    have hp : 0 ≤ z.re/N := by positivity
    have he := exterior_bound (W := W) D G ((↑((N:ℝ)⁻¹) : ℂ) * z) (by rwa [hr])
    rw [hr] at he
    have hi := he.mul (hf N hn) hp le_rfl
      (by rw [add_zero]; exact (div_le_self hz hn').trans hz')
    rw [add_zero] at hi
    apply hi.mono
    have h1 : log K.Z - log E.Z ≤ b := (K.pressure_one_side E).trans hb
    have h2 := Complex.re_le_norm z
    have h3 := v.nonneg
    rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change log K.Z * z.re + ‖z‖ * b ≤ _
    nlinarith [mul_le_mul_of_nonneg_right h1 hz,mul_le_mul_of_nonneg_left h2 h3]

theorem LayerCost.minor (h : LayerCost E b) (z : ℂ) (hz : 0 < z.re) (hz' : z.re ≤ 1)
    (a d : Layer W) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (L : n → Op ι) (R : n → Op κ)
    (hl : ∀ i, unitBall (1-z.re) (L i)) (hr : ∀ j, unitBall (1-z.re) (R j)) :
    ‖(sectionMatrix (block (cp E.gibbs z) a d) L R).det‖ ≤
    (exp (2*b*‖z‖) / √(Fintype.card n:ℝ)^k)^Fintype.card n := by
  obtain ⟨F,h0,hd,hf⟩ := h.step z hz.le hz'
  have he := limit_det E z hz.le hz' F h0 hd hf a d L R hl hr
  rw [cp_from_heat,scale_section,det_smul,norm_mul,norm_pow,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ exp (-((log E.Z:ℂ)*z)).re ^ Fintype.card n)).trans_eq
  rw [← mul_pow,← mul_div_assoc,← exp_add]
  simp

theorem LayerCost.control {u : ℕ} (h : LayerCost E b) (_hu : 0 < u) (hk : k = 8*u)
    (a d : Layer W) (x : ℝ) :
    SlabControl (fun z => block (cp E.gibbs z) a d) x u (4*b*x/u) := by
  constructor
  · exact fun i j => curve_entire E.gibbs.U E.gibbs.U E.gibbs.p (i,a) (j,d)
  · exact fun z hz hz' L R hl hr => thermal_entry E z hz hz' a d L R hl hr
  · intro z hz hz' hsize n fn dn ne L R hl hr
    apply (h.minor z hz hz' a d L R hl hr).trans
    have hs : √(Fintype.card n:ℝ)^k = (Fintype.card n:ℝ)^(4*u) := by
      rw [show k = 2*(4*u) by omega,pow_mul,sq_sqrt (by positivity)]
    rw [hs]
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hsize (by have := h.nonneg; positivity : 0 ≤ 2*b)).trans_eq
      (by ring)

theorem LayerCost.block_cheap {u : ℕ} (h : LayerCost E b) (hu : 0 < u) (hk : k = 8*u)
    (a d : Layer W) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    Cheap (1/x) (block (E.gibbs.eval (fun p => p^x)) a d) (16*exp (4*b*x/u/u)) := by
  rw [← cp_real E.gibbs x hx]
  exact (h.control hu hk a d x).cheap hu hx hx'

end JointAreaLaws.Net
