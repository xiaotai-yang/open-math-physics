import JointAreaLaws.Thermal
import JointAreaLaws.Mixed

/-! Pass from a pair of tests to the exact infimum in the thermal bound. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem normalize_schatten (A : Op ι) {p : ℝ} (hp : 0 < p) :
    ∃ L : Test p ι, (schattenNorm p A : ℂ) • L.val = A := by
  by_cases h : A = 0
  · subst A
    exact ⟨⟨0,by rw [(schattenNorm_eq_zero_iff hp _).mpr rfl]; exact zero_le_one⟩,smul_zero _⟩
  have hn := mt (schattenNorm_eq_zero_iff hp A).mp h
  have he := Complex.ofReal_ne_zero.mpr hn
  refine ⟨⟨(schattenNorm p A : ℂ)⁻¹ • A,?_⟩,smul_inv_smul₀ he A⟩
  rw [schattenNorm_smul hp,norm_inv,Complex.norm_real,Real.norm_of_nonneg (schattenNorm_nonneg _ _),
    inv_mul_cancel₀ hn]

theorem costs_nonempty (p : ℝ) (X : Op (ι × κ)) : (costs p X).Nonempty := by
  obtain ⟨L,R,e,_,_⟩ := schmidt_decomposition X
  exact ⟨_,⟨_,inferInstance,L,R,e,rfl⟩⟩

namespace Box
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} {A : Λ.Region}

theorem joined_smul (L : Op (Λ.Basis A)) (M : Op (Λ.Basis Aᶜ)) (a c : ℂ) :
    joined A (a • L) (c • M) = (a*c) • joined A L M := by
  rw [joined,joined,map_smul,map_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem joined_sum {α : Type} [Fintype α] (L : α → Op (Λ.Basis A)) (M : α → Op (Λ.Basis Aᶜ))
    {X : Op Λ.Config} (h : Λ.across A X = ∑ i, L i ⊗ₖ M i) :
    X = ∑ i, joined A (L i) (M i) := by
  have e := congrArg (fun Y => Matrix.submatrix Y (Λ.split A).symm (Λ.split A).symm) h
  ext a b
  have he := congrArg (fun Y => Y a b) e
  simpa only [submatrix_apply,across,Equiv.apply_symm_apply,Matrix.sum_apply,joined_eq,
    kroneckerMap_apply,matKron] using he

namespace Window
variable (W : Λ.Window R b) (ρ : State Λ.Config)

theorem mixed_pair (hp : ρ.mat.PosDef) (t : ℝ) (X : Op Λ.Config) (hx : ‖X‖ ≤ 1)
    {K : ℝ} (hk : 1 ≤ K) (ho : ∀ f : TestFn Λ, W.Ordered f → ‖f X‖ ≤ K)
    {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (L : Op (Λ.Basis W.A)) (M : Op (Λ.Basis W.BC)) :
    ‖W.ell ρ (x+t*Complex.I) (X * joined W.A L M)‖ ≤
      K * (schattenNorm (1/x) L * schattenNorm (1/x) M) := by
  obtain ⟨L',hl⟩ := normalize_schatten L (by positivity : 0 < 1/x)
  obtain ⟨M',hm⟩ := normalize_schatten M (by positivity : 0 < 1/x)
  conv_lhs => rw [← hl,← hm,joined_smul,Matrix.mul_smul,map_smul,smul_eq_mul,norm_mul,
    norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (schattenNorm_nonneg _ _),
    Real.norm_of_nonneg (schattenNorm_nonneg _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (W.mixed_unit ρ hp t X hx hk ho h0 h1 L' M')
    (mul_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _))

theorem mixed_bound (hp : ρ.mat.PosDef) (t : ℝ) (X : Op Λ.Config) (hx : ‖X‖ ≤ 1)
    {K : ℝ} (hk : 1 ≤ K) (ho : ∀ f : TestFn Λ, W.Ordered f → ‖f X‖ ≤ K)
    {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (Y : Op Λ.Config) :
    ‖W.ell ρ (x+t*Complex.I) (X*Y)‖ ≤ K * projective (1/x) (Λ.across W.A Y) := by
  have hpos := zero_lt_one.trans_le hk
  rw [mul_comm K, ← div_le_iff₀ hpos, projective]
  apply le_csInf (costs_nonempty _ _)
  rintro _ ⟨α,inst,L,M,h,rfl⟩
  rw [div_le_iff₀ hpos,mul_comm _ K,joined_sum L M h, Matrix.mul_sum,map_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    W.mixed_pair ρ hp t X hx hk ho h0 h1 (L i) (M i))

set_option maxHeartbeats 600000 in
theorem witness_horizontal (hp : ρ.mat.PosDef) (z : ℂ) (h0 : 0 < z.re) (h1 : z.re ≤ 1)
    {K : ℝ} (hk : 1 ≤ K)
    (ho : ∀ f : TestFn Λ, W.Ordered f → ‖f (cp W.H.σ (z.im*Complex.I))‖ ≤ K)
    (hr : 0 < R) (hb : 0 < b) :
    ‖W.witness ρ z‖ ≤ K * exp (2 * areaCost D d R * Λ.boundary W.A * scale b) := by
  have hu : ‖cp W.H.σ (z.im*Complex.I)‖ ≤ 1 := (opNorm_unitary
    (cp_unitary W.H.σ W.H.E.faithful _)).le
  have he := W.mixed_bound ρ hp z.im _ hu hk ho h0 h1 (W.H.power z.re)
  rw [Complex.re_add_im, Local.power, ← cp_real _ _ h0, cp_mul,add_comm _ (z.re:ℂ),
    Complex.re_add_im] at he
  rw [witness]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hk))
  rw [cp_real W.H.σ z.re h0]
  apply (W.H.thermal W.A hr hb h0 h1).trans
  apply exp_le_exp.mpr
  have := areaCost_pos D d R
  exact mul_le_mul_of_nonneg_left (scale_mono (mul_le_of_le_one_right hb.le h1)) (by positivity)

end Window
end Box
end JointAreaLaws
