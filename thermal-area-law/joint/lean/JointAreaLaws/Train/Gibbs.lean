import JointAreaLaws.Train.Scaling

/-! The bond dimensions, error and normalization conclusions of Corollary 2. This theorem concerns tensor existence and size. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder
variable {d R : ℕ} {Λ : Box 1 d} {b ε : ℝ} (H : Λ.Local R b)

theorem static (V : Op Λ.Config) : H.probeWord 0 V = H.staticWord V := by
  simp [Box.Local.probeWord,Box.Local.evolve,Box.Local.staticWord]

theorem root_word : H.probeWord 0 1 = H.root := by rw [static,Box.Local.staticWord,mul_one,H.quarter_sq]

theorem observable : Λ.Probe 0 1 :=
  ⟨norm_one.le,∅,by simp,Box.Supported.one _⟩

theorem root_fit (hr : 1 ≤ R) (hb : 0 < b) (hε : Tolerance Λ.length ε) :
    Fits H.root ε (sharpConstant d R 0 0 * fastScale b (accuracyScale Λ.length ε)) := by
  rw [← root_word]
  exact fast H hr hb hε observable (by norm_num)

open scoped Matrix.Norms.Frobenius in
theorem normalize {T : Train Λ} (h : matHsNorm (T.amplitude-H.root) ≤ ε/64) (he : ε < 1) :
    T.amplitude ≠ 0 ∧ matHsNorm (T.normalized-H.root) ≤ ε/2 := by
  have hm : matHsNorm H.root = 1 := root_hs _
  have hv : |matHsNorm T.amplitude-1| ≤ ε/64 := by
    rw [← hm,hs_frobenius,hs_frobenius]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← hs_frobenius];exact h)
  have he' := abs_le.mp hv
  have hp : 0 < matHsNorm T.amplitude := by linarith
  have hn : T.amplitude ≠ 0 := by
    intro ht
    rw [ht,hs_frobenius,norm_zero] at hp
    exact (lt_irrefl _ hp)
  have ht : T.amplitude = (matHsNorm T.amplitude:ℂ) • T.normalized := by
    rw [Train.normalized,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul]
  have hh : matHsNorm (T.normalized-T.amplitude) ≤ ε/64 := by
    calc
      _ = matHsNorm (((1-matHsNorm T.amplitude:ℝ):ℂ) • T.normalized) := by
        congr 1;rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,← ht]
      _ ≤ _ := by
        rw [hs_smul,T.normalized_hs hn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
        exact hv
  have hs := hs_triangle (T.normalized-T.amplitude) (T.amplitude-H.root)
  rw [sub_add_sub_cancel] at hs
  exact ⟨hn,by linarith [matHsNorm_nonneg (T.amplitude-H.root)]⟩

def GibbsTensors : Prop :=
  ∀ d R : ℕ,1 ≤ R → ∃ K : ℝ,0 < K ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε : ℝ),
      Tolerance Λ.length ε →
      ∃ T : Train Λ,
        let x := accuracyScale Λ.length ε
        let B := K*fastScale b x
        grid (needed d (B/2) x) T ∧
        log T.bond ≤ B ∧ log (T.bond^2:ℕ) ≤ B ∧
        matHsNorm T.normalized = 1 ∧ matHsNorm (T.normalized-H.root) ≤ ε/2 ∧
        T.density.PosSemidef ∧ T.density.trace = 1 ∧ trNorm (T.density-H.σ.mat) ≤ ε

theorem gibbs_tensors : GibbsTensors := by
  intro d R hr
  have hk := sharp_pos d R 0 0
  refine ⟨2*sharpConstant d R 0 0,by positivity,?_⟩
  intro b hb Λ H ε hε
  obtain ⟨T,hb',hg,he⟩ := root_fit H hr hb hε
  obtain ⟨hn,ha⟩ := normalize H he hε.2.1
  obtain ⟨hd,hhs,hp,ht,htr⟩ := Train.output H T hn hb' ha
  refine ⟨T,?_,?_,?_,hhs,ha,hp,ht,htr⟩
  · rw [mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hg
  · rw [mul_assoc]
    exact hb'.trans (le_mul_of_one_le_left (mul_nonneg hk.le
      (le_trans (by norm_num) (half_scale hb.le (log_ge_half hε)))) (by norm_num))
  rw [mul_assoc];exact hd


end JointAreaLaws.Trains
