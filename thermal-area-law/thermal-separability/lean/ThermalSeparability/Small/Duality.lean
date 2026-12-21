import ThermalSeparability.StripSeparation

/-! A dual bound for positive matrices whose marginal is *dominated*
by a prescribed state. Compact separation gives the required slack
even for singular marginals. No SDP attainment is assumed. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

theorem positive {W : Op Y} (h : W.IsHermitian)
    (p : ∀ σ : State Y, 0 ≤ (σ.mean W).re) : W.PosSemidef := by
  apply Gibbs.psd_of_pairings
  intro T ht
  by_cases e : trace T = 0
  · simp [ht.trace_eq_zero_iff.mp e]
  let t := trace T
  have h₀ : 0 ≤ t := ht.trace_nonneg
  have hi : 0 ≤ t⁻¹ := by
    have k : (t.re:ℂ) = t := Complex.ext rfl (Complex.nonneg_iff.mp h₀).2
    rw [←k,←Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Complex.nonneg_iff.mp h₀).1,rfl⟩
  let σ := State.ofMatrix _ (ht.smul hi) (by rw [trace_smul,smul_eq_mul];exact inv_mul_cancel₀ e)
  have v : T = t • σ.mat := by
    rw [show σ.mat = t⁻¹ • T from State.ofMatrix_mat _ _ _,smul_smul,mul_inv_cancel₀ e,one_smul]
  rw [trace_mul_comm,v,Matrix.smul_mul,trace_smul,smul_eq_mul]
  apply mul_nonneg h₀
  change 0 ≤ σ.mean W
  rw [←mean_real σ h]
  exact Complex.nonneg_iff.mpr ⟨p σ,rfl⟩

theorem matrix_of_linear (f : Op Y →L[ℝ] ℝ) :
    ∃ W : Op Y, W.IsHermitian ∧ ∀ σ : State Y, (σ.mean W).re = f σ.mat := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op Y)
  let a : Op Y →L[ℂ] ℂ := StrongDual.extendRCLike f
  let V := Gibbs.represent a
  refine ⟨(1/2:ℂ) • (V+Vᴴ),(isHermitian_add_transpose_self V).smul
    (show IsSelfAdjoint (1/2:ℂ) by simp [IsSelfAdjoint]),?_⟩
  intro σ
  have e : (σ.mean V).re = f σ.mat := by
    rw [State.mean,trace_mul_comm,show V = _ from rfl,Gibbs.trace_represent]
    exact StrongDual.re_extendRCLike_apply (𝕜:=ℂ) f σ.mat
  rw [State.mean_smul,State.mean_add,State.mean_star,Complex.star_def,←e]
  simp [Complex.mul_re]
  ring

def scores (M : Op (A × Y)) : Set (Op Y × ℝ) :=
  convexHull ℝ
    ((fun X => (X,0)) '' densities Y ∪
     (fun X => (matPtrace1 X,evaluation M X)) '' densities (A × Y))

theorem scores_compact (M : Op (A × Y)) : IsCompact (scores M) := by
  have e : Continuous (fun X : Op (A × Y) => matPtrace1 X) :=
    (ptr A Y).continuous_of_finiteDimensional
  exact compact_hull (((compact_densities Y).image (continuous_id.prodMk continuous_const)).union
    ((compact_densities _).image (e.prodMk (evaluation M).continuous_of_finiteDimensional)))

theorem scores_bound (M : Op (A × Y)) {p : Op Y × ℝ} (hp : p ∈ scores M) :
    ∃ X : Op (A × Y), X.PosSemidef ∧ matPtrace1 X ≤ p.1 ∧ evaluation M X = p.2 := by
  let S := {p : Op Y × ℝ | ∃ X : Op (A × Y), X.PosSemidef ∧
    matPtrace1 X ≤ p.1 ∧ evaluation M X = p.2}
  have cv : Convex ℝ S := by
    rintro p ⟨X,hX,hx,kx⟩ q ⟨Z,hZ,hz,kz⟩ a b ha hb _
    refine ⟨a • X + b • Z,?_,?_,?_⟩
    · erw [←Complex.coe_smul a X,←Complex.coe_smul b Z]
      exact (posSemidef_smul_nonneg hX ha).add (posSemidef_smul_nonneg hZ hb)
    · change matPtrace1 _ ≤ a • p.1 + b • q.1
      erw [←Complex.coe_smul a X,←Complex.coe_smul b Z,←Complex.coe_smul a p.1,
        ←Complex.coe_smul b q.1,matPtrace1_add,matPtrace1_smul,matPtrace1_smul]
      exact add_le_add (Repetition.scale_order hx ha) (Repetition.scale_order hz hb)
    · rw [map_add,map_smul,map_smul,kx,kz];rfl
  refine convexHull_min ?_ cv hp
  rintro _ (⟨_,⟨σ,rfl⟩,rfl⟩|⟨_,⟨σ,rfl⟩,rfl⟩)
  · exact ⟨0,PosSemidef.zero,by rw [show matPtrace1 (0:Op (A × Y)) = 0 from map_zero (ptr A Y)]; exact σ.psd.nonneg,map_zero _⟩
  · exact ⟨_,σ.psd,le_rfl,rfl⟩



theorem dominate (σ : State Y) {M : Op (A × Y)} (hM : M.IsHermitian)
    (he : 0 < ε) (bound : ∀ X : Op (A × Y), X.PosSemidef → matPtrace1 X ≤ σ.mat →
      evaluation M X ≤ ε) :
    ∃ W : Op Y, W.PosSemidef ∧ M ≤ sndOp A Y W ∧ (σ.mean W).re ≤ 2*ε := by
  have hh : (σ.mat,2*ε) ∉ scores M := by
    intro h
    obtain ⟨X,hX,g,k⟩ := scores_bound M h
    have v : 2*ε ≤ ε := k.symm.trans_le (bound X hX g)
    linarith
  obtain ⟨f,s,fs,sf⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (scores_compact M).isClosed hh
  let t := f (0,1)
  have split (X : Op Y) (v : ℝ) : f (X,v) = f (X,0)+v*t := by
    rw [show (X,v) = (X,(0:ℝ)) + v • ((0:Op Y),(1:ℝ)) by simp; exact smul_zero v,map_add,map_smul,smul_eq_mul]
  have base (τ : State Y) : f (τ.mat,0) < s :=
    fs _ (subset_convexHull ℝ _ (.inl ⟨_,⟨τ,rfl⟩,rfl⟩))
  rw [split] at sf
  have ht : 0 < t := pos_of_mul_pos_right (by linarith only [sf,base σ] : 0 < 2*ε*t) (by positivity)
  obtain ⟨V,hV,hv⟩ := matrix_of_linear (f.comp (ContinuousLinearMap.inl ℝ (Op Y) ℝ))
  let W := (↑t⁻¹:ℂ) • ((s:ℂ) • (1:Op Y)-V)
  have hw : W.IsHermitian :=
    ((isHermitian_one.smul (show IsSelfAdjoint (s:ℂ) by simp [IsSelfAdjoint])).sub hV).smul
      (show IsSelfAdjoint (↑t⁻¹:ℂ) by simp [IsSelfAdjoint])
  have e (τ : State Y) : (τ.mean W).re = (s - f (τ.mat,0))/t := by
    unfold W
    rw [State.mean_smul,State.mean_diff,State.mean_smul,State.mean_one,mul_one,
      Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,hv,inv_mul_eq_div]
    rfl
  refine ⟨W,positive hw (fun τ => (e τ).symm ▸ div_nonneg (sub_nonneg.mpr (base τ).le) ht.le),?_,?_⟩
  · rw [Matrix.le_iff]
    apply positive ((embed_hermitian _ hw).sub hM)
    intro τ
    have j : f ((right τ).mat,(τ.mean M).re) < s := by
      rw [right_mat,←eval_mean]
      exact fs _ (subset_convexHull ℝ _ (.inr ⟨_,⟨τ,rfl⟩,rfl⟩))
    rw [split] at j
    rw [State.mean_diff,mean_snd,Complex.sub_re,e,sub_nonneg,le_div_iff₀ ht]
    linarith only [j]
  · rw [e,div_le_iff₀ ht];linarith only [sf]

end ThermalSeparability.Small
