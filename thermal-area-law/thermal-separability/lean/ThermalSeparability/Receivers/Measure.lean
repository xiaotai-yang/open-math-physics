import ThermalSeparability.Receivers.Purity

/-! A local two-outcome measurement. The reference innovation associated
to its first outcome is exactly a slice of the correlation matrix. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W Y : Type} [Fintype R] [Fintype W] [Fintype Y]
  [DecidableEq R] [DecidableEq W] [DecidableEq Y]

def sample (X : Op (R × Y)) : Op Y →ₗ[ℂ] Op R where
  toFun T := matPtrace2 (X * sndOp R Y T)
  map_add' A B := by rw [map_add,Matrix.mul_add,matPtrace2_add]
  map_smul' c T := by rw [map_smul,Matrix.mul_smul,matPtrace2_smul];rfl

theorem sample_apply (X : Op (R × Y)) (T : Op Y) (r s : R) :
    sample X T r s = ∑ i, ∑ j, X (r,i) (s,j) * T j i := by
  change matPtrace2 (X * sndOp R Y T) r s = _
  rw [snd_eq]
  simp [matPtrace2,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_ite]

theorem sample_one (X : Op (R × Y)) : sample X 1 = matPtrace2 X := by
  change matPtrace2 (X * sndOp R Y 1) = _
  rw [map_one,mul_one]

theorem sample_pos {X : Op (R × Y)} (hp : X.PosSemidef)
    {T : Op Y} (h : T.PosSemidef) : (sample X T).PosSemidef := by
  obtain ⟨K,hK⟩ := psd_gram h
  have hs : sample X T = matPtrace2 (sndOp R Y K * X * (sndOp R Y K)ᴴ) := by
    apply trace_ext
    intro M
    change trace (matPtrace2 (X*sndOp R Y T) * M) = _
    rw [← trace_mul_matKron_left,← trace_mul_matKron_left]
    change trace (X * sndOp R Y T * fstOp R Y M) =
      trace (sndOp R Y K * X * (sndOp R Y K)ᴴ * fstOp R Y M)
    rw [Matrix.mul_assoc,← embed_star,Matrix.mul_assoc,Matrix.mul_assoc,
      trace_mul_comm (sndOp R Y K)]
    rw [← Matrix.mul_assoc (X), Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [fst_snd,← snd_fst,← Matrix.mul_assoc (sndOp R Y Kᴴ),← map_mul,hK]
  rw [hs]
  exact posSemidef_matPtrace2 (hp.mul_mul_conjTranspose_same _)

theorem sample_le {X : Op (R × Y)} (hp : X.PosSemidef)
    {T : Op Y} (h : T ≤ 1) : sample X T ≤ matPtrace2 X := by
  have hs := sample_pos hp (Matrix.le_iff.mp h)
  rw [map_sub,sample_one] at hs
  exact Matrix.le_iff.mpr hs

theorem sample_trace (ρ : State (R × Y)) (T : Op Y) :
    (sample ρ.mat T).trace = (right ρ).mean T := by
  change (matPtrace2 (ρ.mat * sndOp R Y T)).trace = _
  rw [trace_matPtrace2,← mean_snd]
  rfl

def correlation (ρ : State (R × Y)) := ((left ρ).prod (right ρ)).mat - ρ.mat

theorem sample_correlation (ρ : State (R × Y)) (T : Op Y) :
    sample (correlation ρ) T = (right ρ).mean T • (left ρ).mat - sample ρ.mat T := by
  change matPtrace2 (correlation ρ * sndOp R Y T) = _
  have h : ∀ X Y : Op (R × Y), matPtrace2 (X-Y) = matPtrace2 X - matPtrace2 Y := by
    intro X Y
    ext r s : 1
    simp [matPtrace2,sum_sub_distrib]
  rw [correlation,State.prod_mat,Matrix.sub_mul,h,snd_eq,←mul_kronecker_mul,mul_one,
    show matPtrace2 ((left ρ).mat ⊗ₖ ((right ρ).mat * T)) = _ from matPtrace2_matKron _ _]
  simp only [sample,State.mean,LinearMap.coe_mk,AddHom.coe_mk,snd_eq]

def placeLast (ρ : State (R × Y × W)) :=
  (onRight ρ (Equiv.prodComm W Y)).relabel (Equiv.prodAssoc R W Y)

theorem sample_compat (ρ : State (R × Y × W)) (T : Op Y) :
    matPtrace2 (sample (placeLast ρ).mat T) = sample (pairLeft ρ).mat T := by
  ext r s : 1
  simp only [matPtrace2,sample_apply,placeLast,onRight, State.relabel_mat,submatrix_apply,
    pairLeft_mat,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem innovation_eq (ρ : State (R × Y × W)) {T : Op Y} (hp : T.PosSemidef) :
    innovation (left (pairRight ρ)) (sample (placeLast ρ).mat T) =
      sample (correlation (pairLeft ρ)) T := by
  have h := trace_real (sample_pos (placeLast ρ).psd hp).1
  rw [innovation, h,←trace_matPtrace2 (sample _ T), sample_compat, sample_correlation,
    sample_trace,pairRight_ref,pairLeft_ref]

theorem piece_bound {C : ℝ} {g : Panel R W} (hg : Cap C g) (hc : 0 ≤ C)
    (ρ : State (R × Y × W)) {T : Op Y} (hp : T.PosSemidef) (ht : T ≤ 1) :
    g (pairRight ρ).mat + C * matHsNorm (sample (correlation (pairLeft ρ)) T)^2 ≤
      C * (1 - matHsNorm (left ρ).mat ^ 2) := by
  have h1 := sample_pos (placeLast ρ).psd hp
  have h2 := sample_le (placeLast ρ).psd ht
  have he : matPtrace2 (placeLast ρ).mat = (pairRight ρ).mat := (left_mat _).symm
  rw [he] at h2
  have hh := hg.binary hc _ h1 h2
  rw [innovation_eq ρ hp,pairRight_ref] at hh
  exact hh

end ThermalSeparability.Receivers
