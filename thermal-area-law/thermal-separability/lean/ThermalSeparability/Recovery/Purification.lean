import ThermalSeparability.Signed.Polar

/-!
# The purification lemma in rectangular coordinates

The kernel identifies the physical row dimension only. The two
environment dimensions may be different. The output is an isometry on
the entire input Hilbert space.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {R B C : Type} [Fintype R] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq B] [DecidableEq C]


theorem rect_norm {V : Matrix B R ℂ} (hv : V * Vᴴ ≤ 1) : ‖V‖ ≤ 1 := by
  have hp := posSemidef_mul_conjTranspose_self V
  have h : ‖V*Vᴴ‖ ≤ 1 := by
    apply Gibbs.norm_of_hermitian_tests hp.1 zero_le_one
    intro ρ
    rw [← mean_real ρ hp.1,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Complex.nonneg_iff.mp (ρ.mean_nonneg hp)).1]
    exact (mean_mono_re ρ hv).trans_eq (by simp)
  have e : ‖V‖ * ‖V‖ ≤ 1 := by
    simpa only [l2_opNorm_conjTranspose] using
      (show ‖Vᴴ‖ * ‖Vᴴ‖ ≤ 1 by
        rw [←l2_opNorm_conjTranspose_mul_self,conjTranspose_conjTranspose];exact h)
  nlinarith

theorem gram_state (V : Matrix R B ℂ) (hv : matHsNorm V = 1) :
    ∃ σ : State R, σ.mat = gram V ∧
      ∃ U : Matrix B R ℂ, ‖U‖ ≤ 1 ∧ V * U = σ.eval sqrt := by
  have h : (gram V).PosSemidef := posSemidef_mul_conjTranspose_self _
  have ht : (gram V).trace = 1 := by
    rw [← trace_real h.1,gram_trace,hv,one_pow,Complex.ofReal_one]
  let σ := State.ofMatrix _ h ht
  have he : σ.mat = gram V := State.ofMatrix_mat _ _ _
  obtain ⟨U,hu,eq⟩ := polar_factor Vᴴ σ (by rw [conjTranspose_conjTranspose,he];rfl)
  have hh := congrArg Matrix.conjTranspose eq
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,root_star] at hh
  exact ⟨σ,he,U,rect_norm hu,hh⟩

theorem same_columns [Nonempty B] (X Y : Matrix R B ℂ)
    (hx : matHsNorm X = 1) (hy : matHsNorm Y = 1) :
    ∃ U ∈ unitaryGroup B ℂ, matHsNorm (X-Y*U)^2 ≤ trNorm (gram X-gram Y) := by
  obtain ⟨ρ,hρ,L,hl,eL⟩ := gram_state X hx
  obtain ⟨σ,hσ,K,hk,eK⟩ := gram_state Y hy
  obtain ⟨W,hw,_,he⟩ := exists_polar_decomp (Xᴴ * Y)
  have ht : trace (Xᴴ * (Y * Wᴴ)) = ↑(trNorm (Xᴴ*Y)) := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← he,trNorm_eq_trace_matAbs]
  refine ⟨Wᴴ,unitaryGroup_conjTranspose hw,?_⟩
  rw [hs_diff_unit _ _ hx ((matHsNorm_mul_unitary_right (unitaryGroup_conjTranspose hw) _).trans hy),
    ht,Complex.ofReal_re,← hρ,← hσ]
  have hbound : (trace ((ρ.eval sqrt)ᴴ * σ.eval sqrt)).re ≤ trNorm (Xᴴ*Y) := by
    rw [←eL,←eK,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_cycle,
      ←Matrix.mul_assoc,Matrix.mul_assoc]
    apply (Complex.re_le_norm _).trans
    apply (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    apply mul_le_of_le_one_left (trNorm_nonneg _)
    exact (l2_opNorm_mul _ _).trans (mul_le_one₀ hk (norm_nonneg _)
      (by rw [l2_opNorm_conjTranspose];exact hl))
  have hs := powers_stormer ρ.psd σ.psd
  rw [← spectral_eval,← spectral_eval,← matHsNorm_sq,hs_diff_unit _ _ (root_hs _) (root_hs _)] at hs
  linarith

def padColumn (f : B → C) := (1:Op C).submatrix f id

omit [Fintype B] in
theorem padColumn_iso (f : B → C) (h : Function.Injective f) :
    gram (padColumn f) = 1 := by
  rw [gram,padColumn,conjTranspose_submatrix,conjTranspose_one,
    show id = (Equiv.refl C : C → C) from rfl,submatrix_mul_equiv,one_mul,submatrix_one f h]

theorem purify [Nonempty C] (X : Matrix R C ℂ) (Y : Matrix R B ℂ)
    (hx : matHsNorm X = 1) (hy : matHsNorm Y = 1) (f : B → C) (hf : Function.Injective f) :
    ∃ P : Matrix B C ℂ, P * Pᴴ = 1 ∧ matHsNorm (X-Y*P)^2 ≤ trNorm (gram X-gram Y) := by
  have h := gram_iso Y (show padColumn f * (padColumn f)ᴴ = 1 from padColumn_iso _ hf)
  obtain ⟨U,hu,he⟩ := same_columns X (Y * padColumn f) hx (hs_one_of_gram h hy)
  refine ⟨padColumn f * U,gram_equiv hu _ |>.trans (padColumn_iso f hf),?_⟩
  rwa [h, Matrix.mul_assoc Y] at he

end ThermalSeparability
