import JointAreaLaws.Plane.Loss

/-! Dilution in the first argument. This permits an estimate around the
midpoint even when the two original states are far apart. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs CkgGap Real Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def blend (σ ρ : State I) (a : ℝ) := ((1-a:ℝ):ℂ) • σ.mat + (a:ℂ) • ρ.mat

theorem blend_exists {σ ρ : State I} (hσ : σ.Faithful) (hρ : ρ.Faithful)
    {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : ∃ P : State I, P.Faithful ∧ P.mat = blend σ ρ a := by
  have hp : (blend σ ρ a).PosDef := posDef_convex_comb (pd_state hσ) (pd_state hρ) ha.1 ha.2
  have ht : (blend σ ρ a).trace = 1 := by
    simp only [blend,trace_add,trace_smul,smul_eq_mul,State.trace_mat,mul_one,Complex.ofReal_sub,Complex.ofReal_one,sub_add_cancel]
  exact ⟨State.ofMatrix _ hp.posSemidef ht,fun i => hp.eigenvalues_pos i,State.ofMatrix_mat _ _ _⟩

theorem blend_shift (σ ρ : State I) (a : ℝ) :
    blend σ ρ a = σ.mat + (a:ℂ) • (ρ.mat - σ.mat) := by
  simp only [blend,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
  abel

theorem blend_left {σ ρ P : State (I × J)} {a : ℝ} (he : P.mat = blend σ ρ a) :
    (left P).mat = blend (left σ) (left ρ) a := by
  simp only [left_mat,he,blend,matPtrace2_add,matPtrace2_smul]

theorem entropy_blend {σ ρ P : State I} {a : ℝ} (he : P.mat = blend σ ρ a) :
    a * ρ.entropy σ - P.entropy σ = (1-a)*σ.entropy P + a*ρ.entropy P := by
  have hm (M : Op I) :
      (P.mean M).re = (1-a)*(σ.mean M).re + a*(ρ.mean M).re := by
    simp only [State.mean,he,blend,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,
      smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  simp only [State.entropy,State.mean_diff,Complex.sub_re,hm]
  ring

variable [Nonempty J] {σ ρ : State (I × J)}

theorem entropy_contract (hp : ρ.Faithful) (hq : σ.Faithful) {P : State (I × J)}
    (hP : P.Faithful) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (he : P.mat = blend σ ρ a) :
    P.entropy σ - (left P).entropy (left σ) ≤ a*(ρ.entropy σ - (left ρ).entropy (left σ)) := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (entropy_dpi hq hP) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (entropy_dpi hp hP) ha.1)
  linarith [entropy_blend he,entropy_blend (blend_left he)]

theorem loss_bound (hp : ρ.Faithful) (hq : σ.Faithful)
    (hm : (σ.mat-(ρ.mat-σ.mat)).PosSemidef) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (S : Op (I × J)) (hw : d ≤ dotR S (ρ.mat-σ.mat)) (hn : neutral σ.mat S ≤ 1)
    (ho : hidden σ.mat S) :
    d^6 / 8388608 ≤ ρ.entropy σ - (left ρ).entropy (left σ) := by
  let a := d^2/1024
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold a; positivity,by unfold a;nlinarith⟩
  obtain ⟨P,hP,he⟩ := blend_exists hq hp ha
  have ht : Segment σ.mat (ρ.mat-σ.mat) :=
    ⟨σ.psd,by rw [σ.trace_mat,Complex.one_re],by rw [add_sub_cancel];exact ρ.psd,hm⟩
  have h := (gain_loss hP hq ht (he.trans (blend_shift _ _ _)) hd hd' rfl hw hn ho).trans
    (entropy_contract hp hq hP ha he)
  apply le_of_mul_le_mul_left _ (by unfold a;positivity : 0 < a)
  apply le_trans _ h
  unfold a;exact le_of_eq (by ring)

end JointAreaLaws.Plane
