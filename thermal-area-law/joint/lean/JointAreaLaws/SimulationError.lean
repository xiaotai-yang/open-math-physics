import JointAreaLaws.Dynamics

/-!
Error propagation for tensor algorithms. The purification output is represented
by a matrix of amplitudes, so tracing out the copy gives X Xᴴ. Correlation
functions use bilinear traces, including for non-Hermitian probes.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
theorem hs_frobenius (X : Op ι) : matHsNorm X = ‖X‖ := by
  simp only [matHsNorm, matHsNormSq_eq_sum, frobenius_norm_def, sqrt_eq_rpow, Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
theorem hs_triangle (A B : Op ι) : matHsNorm (A + B) ≤ matHsNorm A + matHsNorm B := by
  simp only [hs_frobenius]
  exact norm_add_le _ _

open scoped Matrix.Norms.L2Operator ComplexOrder

omit [DecidableEq ι] in
theorem gram_density (X : Op ι) (hx : matHsNorm X = 1) :
    (X * Xᴴ).PosSemidef ∧ trace (X * Xᴴ) = 1 := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose X
  refine ⟨hp,Complex.ext ?_ (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm⟩
  rw [trace_mul_comm]
  change matHsNormSq X = 1
  rw [← matHsNorm_sq, hx, one_pow]

theorem gram_stability (X Y : Op ι) :
    trNorm (X * Xᴴ - Y * Yᴴ) ≤ matHsNorm (X - Y) * (matHsNorm X + matHsNorm Y) := by
  have e : X * Xᴴ - Y * Yᴴ = (X - Y) * Xᴴ + Y * (X - Y)ᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine (trNorm_add_le _ _).trans
    ((add_le_add (trNorm_mul_le_hsNorm_mul_hsNorm _ _) (trNorm_mul_le_hsNorm_mul_hsNorm _ _)).trans ?_)
  rw [matHsNorm_conjTranspose, matHsNorm_conjTranspose]
  exact le_of_eq (by ring)

/-- From the first output of Corollary 2 to the second one. -/
theorem purification_to_gibbs (σ : State ι) (X : Op ι) (hx : matHsNorm X = 1)
    {ε : ℝ} (he : matHsNorm (X - σ.eval sqrt) ≤ ε/2) :
    (X * Xᴴ).PosSemidef ∧ trace (X * Xᴴ) = 1 ∧ trNorm (X * Xᴴ - σ.mat) ≤ ε := by
  have h := gram_stability X (σ.eval sqrt)
  have e : (σ.eval sqrt).IsHermitian := by rw [spectral_eval]; exact hermFn_isHermitian _ _
  rw [e.eq, root_sq, hx, root_hs] at h
  exact ⟨(gram_density X hx).1,(gram_density X hx).2,by linarith⟩

theorem hs_left (V X : Op ι) (hv : ‖V‖ ≤ 1) : matHsNorm (V * X) ≤ matHsNorm X :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans (mul_le_of_le_one_left (matHsNorm_nonneg _) hv)

theorem hs_right (X V : Op ι) (hv : ‖V‖ ≤ 1) : matHsNorm (X * V) ≤ matHsNorm X :=
  (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans (mul_le_of_le_one_right (matHsNorm_nonneg _) hv)

theorem trace_stability (A B X Y : Op ι) {η : ℝ} (hη : 0 ≤ η)
    (ha : matHsNorm A ≤ 1) (hb : matHsNorm B ≤ 1)
    (hx : matHsNorm (X-A) ≤ η) (hy : matHsNorm (Y-B) ≤ η) :
    ‖trace (X * Y) - trace (A * B)‖ ≤ 2*η + η^2 := by
  have hyy : matHsNorm Y ≤ η + 1 := by
    have h := (hs_triangle (Y-B) B).trans (add_le_add hy hb)
    rwa [sub_add_cancel] at h
  have e : X * Y - A * B = (X-A) * Y + A * (Y-B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← trace_sub, e, trace_add]
  refine (norm_add_le _ _).trans ?_
  have p := (norm_trace_mul_le_hsNorm (X-A) Y).trans
    (mul_le_mul hx hyy (matHsNorm_nonneg _) hη)
  have q := (norm_trace_mul_le_hsNorm A (Y-B)).trans
    (mul_le_mul ha hy (matHsNorm_nonneg _) zero_le_one)
  linarith

theorem symmetric_hs {T : Op ι} (hT : T.IsHermitian) (ht : matHsNorm (T*T) = 1)
    {V : Op ι} (hv : ‖V‖ ≤ 1) : matHsNorm (T * V * T) ≤ 1 := by
  have h := (hs_left Vᴴ (T*T*V) (by rwa [l2_opNorm_conjTranspose])).trans
    ((hs_right (T*T) V hv).trans_eq ht)
  have e : trace ((T * V * T)ᴴ * (T * V * T)) = trace ((Vᴴ * (T*T*V)) * (T*T)) := by
    rw [conjTranspose_mul, conjTranspose_mul, hT.eq]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm T]
    simp only [Matrix.mul_assoc]
  apply le_of_sq_le_sq _ zero_le_one
  rw [matHsNorm_sq, matHsNormSq, matInner, e, one_pow]
  exact (Complex.re_le_norm _).trans ((norm_trace_mul_le_hsNorm _ _).trans
    (by rw [ht,mul_one]; exact h))

namespace Box.Local
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (H : Λ.Local R b)

theorem evolve_norm (s : ℝ) (P : Op Λ.Config) : ‖H.evolve s P‖ = ‖P‖ := by
  let A := ((s : ℂ) * Complex.I) • H.E.mat
  have e : Aᴴ = -A := by
    simp [A, conjTranspose_smul, H.E.hermitian.eq]
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op Λ.Config)
  have hu : NormedSpace.exp A ∈ unitary (Op Λ.Config) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr e)
  have he : (-(s : ℂ) * Complex.I) • H.E.mat = Aᴴ := by rw [e,neg_mul,neg_smul]
  rw [evolve, he, Matrix.exp_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (show (NormedSpace.exp A)ᴴ ∈ unitary _ from Unitary.star_mem hu), CStarRing.norm_mem_unitary_mul _ hu]

theorem quarter_sq : H.power (1/4) * H.power (1/4) = H.root := by
  rw [power, root, spectral_eval, spectral_eval, hermFn_mul]
  unfold hermFn
  congr 2
  apply congrArg diagonal
  funext i
  dsimp only
  rw [← Real.rpow_add (pd_state H.E.faithful |>.eigenvalues_pos i), sqrt_eq_rpow]
  norm_num

theorem word_hs {P : Op Λ.Config} (hp : ‖P‖ ≤ 1) (s : ℝ) :
    matHsNorm (H.probeWord s P) ≤ 1 := by
  apply symmetric_hs
  · rw [power, spectral_eval]; exact hermFn_isHermitian _ _
  · rw [quarter_sq]; exact root_hs _
  · rwa [evolve_norm]

def staticWord (V : Op Λ.Config) := H.power (1/4) * V * H.power (1/4)

theorem static_hs {V : Op Λ.Config} (hv : ‖V‖ ≤ 1) : matHsNorm (H.staticWord V) ≤ 1 := by
  apply symmetric_hs _ _ hv
  · rw [power, spectral_eval]; exact hermFn_isHermitian _ _
  · rw [quarter_sq]; exact root_hs _

theorem otoc_trace (s : ℝ) (V W : Op Λ.Config) :
    H.otoc s V W = trace ((V * H.probeWord s W)^2) := by
  rw [otoc, probeWord, sq, sq]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (H.power (1/4))]
  simp only [Matrix.mul_assoc]

theorem twoPoint_trace (s : ℝ) (V W : Op Λ.Config) :
    H.twoPoint s V W = trace (H.staticWord V * H.probeWord s W) := by
  rw [twoPoint, staticWord, probeWord, ← quarter_sq]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (H.power (1/4))]
  simp only [Matrix.mul_assoc]

/-- One approximate evolved word suffices for both contractions. -/
theorem correlate (s : ℝ) (V W X Y : Op Λ.Config) (hv : ‖V‖ ≤ 1) (hw : ‖W‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (hx : matHsNorm (X - H.staticWord V) ≤ ε/4)
    (hy : matHsNorm (Y - H.probeWord s W) ≤ ε/4) :
    ‖trace ((V * Y)^2) - H.otoc s V W‖ ≤ ε ∧
    ‖trace (X * Y) - H.twoPoint s V W‖ ≤ ε := by
  have he : 2*(ε/4) + (ε/4)^2 ≤ ε := by nlinarith
  have hB := H.word_hs hw s
  have hVB := (hs_left V _ hv).trans hB
  have hY : matHsNorm (V * Y - V * H.probeWord s W) ≤ ε/4 := by
    rw [← Matrix.mul_sub]
    exact (hs_left V _ hv).trans hy
  rw [otoc_trace, twoPoint_trace, sq, sq]
  exact ⟨(trace_stability _ _ _ _ (by positivity) hVB hVB hY hY).trans he,
    (trace_stability _ _ _ _ (by positivity) (H.static_hs hv) hB hx hy).trans he⟩

end Box.Local
end JointAreaLaws
