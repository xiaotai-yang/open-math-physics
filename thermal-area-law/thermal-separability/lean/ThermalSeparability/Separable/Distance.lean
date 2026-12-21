import ThermalSeparability.Information
import ThermalSeparability.Scalar

/-! Marginal tests are admissible. The unhalved trace norm of a
Hermitian difference is attained by the Hermitian part of a unitary. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem trace_witness [Nonempty A] {X : Op A} (h : X.IsHermitian) :
    ∃ M : Op A, M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ evaluation M X = trNorm X := by
  obtain ⟨U,hu,_,he⟩ := exists_polar_decomp X
  have h1 : trace (Uᴴ * X) = ↑(trNorm X) := he ▸ (trNorm_eq_trace_matAbs X).symm
  have h2 : trace (U * X) = ↑(trNorm X) := by
    have e := trace_conjTranspose (Uᴴ * X)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,h.eq,trace_mul_comm,h1,
      Complex.star_def,Complex.conj_ofReal] at e
    exact e
  refine ⟨(1/2:ℂ) • (U+Uᴴ),?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose,
      add_comm,show star (1/2:ℂ) = 1/2 by norm_num]
  · rw [norm_smul, norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    have h3 : ‖U‖ = 1 := opNorm_unitary hu
    have h4 : ‖Uᴴ‖ = 1 := by rw [l2_opNorm_conjTranspose,h3]
    linarith [norm_add_le U Uᴴ]
  · change (trace (_ * X)).re = _
    rw [Matrix.smul_mul, Matrix.add_mul,trace_smul,trace_add,h1,h2,smul_eq_mul]
    rw [show (1/2:ℂ) * (↑(trNorm X) + ↑(trNorm X)) = ↑(trNorm X) by ring]
    rfl

theorem tr_smul (a : ℂ) (X : Op A) : trNorm (a • X) = ‖a‖ * trNorm X := by
  simpa only [sx_one] using sx_smul (show 0 ≤ (1:ℝ) from zero_le_one) a X

theorem tr_reverse (X Y : Op A) : trNorm (X-Y) = trNorm (Y-X) := by
  have h := tr_smul (-1) (Y-X)
  simpa only [neg_smul,one_smul,neg_sub,norm_neg,norm_one,one_mul] using h

theorem tr_pair_le [Nonempty A] (X : Op A) {M : Op A} (h : ‖M‖ ≤ 1) :
    |evaluation M X| ≤ trNorm X :=
  (Complex.abs_re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (trNorm_nonneg _) h))

theorem fst_admissible {M : Op A} (hh : M.IsHermitian) (hm : ‖M‖ ≤ 1) :
    Admissible (fstOp A B M) := by
  refine ⟨embed_hermitian _ hh,(embed_norm _ _).trans hm,?_⟩
  have h : pt (fstOp A B M) = fstOp A B Mᵀ := rfl
  rw [h]
  exact (embed_norm _ _).trans_eq (op_transpose M) |>.trans hm

theorem snd_admissible {M : Op B} (hh : M.IsHermitian) (hm : ‖M‖ ≤ 1) :
    Admissible (sndOp A B M) := by
  have h : pt (sndOp A B M) = sndOp A B M := by
    ext i j : 1
    simp only [pt,of_apply,snd_eq,kroneckerMap_apply,one_apply,eq_comm]
  exact ⟨embed_hermitian _ hh,(embed_norm _ _).trans hm,
    h ▸ (embed_norm (sndOp A B) M).trans hm⟩

theorem ppt_marginals {ρ σ : State (A × B)} {ε : ℝ}
    (h : PPTClose ρ.mat σ.mat ε) :
    trNorm ((left ρ).mat-(left σ).mat) ≤ ε ∧ trNorm ((right ρ).mat-(right σ).mat) ≤ ε := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  letI : Nonempty B := (nonempty_state ρ).map Prod.snd
  constructor
  · obtain ⟨M,hh,hm,he⟩ := trace_witness ((left ρ).psd.1.sub (left σ).psd.1)
    have hf : evaluation (fstOp A B M) (ρ.mat-σ.mat) ≤ ε := h _ (fst_admissible hh hm)
    rw [map_sub,eval_mean,eval_mean,mean_fst,mean_fst] at hf
    rwa [←he,map_sub,eval_mean,eval_mean]
  · obtain ⟨M,hh,hm,he⟩ := trace_witness ((right ρ).psd.1.sub (right σ).psd.1)
    have hf : evaluation (sndOp A B M) (ρ.mat-σ.mat) ≤ ε := h _ (snd_admissible hh hm)
    rw [map_sub,eval_mean,eval_mean,mean_snd,mean_snd] at hf
    rwa [←he,map_sub,eval_mean,eval_mean]

theorem PPTClose.plus_trace {ρ σ τ : State (A × B)} {ε δ : ℝ}
    (h : PPTClose ρ.mat σ.mat ε) (he : trNorm (σ.mat-τ.mat) ≤ δ) :
    PPTClose ρ.mat τ.mat (ε+δ) := by
  letI := nonempty_state ρ
  intro M hm
  change evaluation M (ρ.mat-τ.mat) ≤ _
  rw [show ρ.mat - τ.mat = ρ.mat - σ.mat + (σ.mat - τ.mat) by abel,map_add]
  exact add_le_add (h M hm) ((abs_le.mp (tr_pair_le _ hm.2.1)).2.trans he)

theorem swap_sep {X : Op (A × B)} (h : Separable X) :
    Separable (X.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := by
  let L := realPartMap (renameOp (Equiv.prodComm B A)).toLinearMap
  have he : products A B ⊆ L ⁻¹' convexHull ℝ (products B A) := by
    rintro _ ⟨ρ,σ,rfl⟩
    have ht : L (ρ.prod σ).mat = (σ.prod ρ).mat := by
      rw [State.prod_mat,State.prod_mat]
      ext i j : 1
      exact mul_comm _ _
    change Separable (L (ρ.prod σ).mat)
    rw [ht]
    exact product_separable σ ρ
  exact convexHull_min he ((convex_convexHull _ _).linear_preimage _) h

end ThermalSeparability
