import ThermalSeparability.Information.Choi
import ThermalSeparability.Quantum.Processing

/-! Realizing the prediction as a local isometry followed by a trace.
The latter gives the information bound even on a singular input. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R B Y I : Type} [Fintype R] [Fintype B] [Fintype Y] [Fintype I]
  [DecidableEq R] [DecidableEq B] [DecidableEq Y] [DecidableEq I]

theorem psd_gram {X : Op B} (h : X.PosSemidef) : ∃ K : Op B, Kᴴ*K = X := by
  refine ⟨hermFn h.1 sqrt,?_⟩
  rw [(hermFn_isHermitian h.1 sqrt).eq,hermFn_mul]
  apply Eq.trans _ (hermFn_eq_spectral h.1)
  unfold hermFn
  congr 2
  apply congrArg diagonal
  exact funext fun i => congrArg Complex.ofReal (mul_self_sqrt (h.eigenvalues_nonneg i))

omit [Fintype I] [Fintype B] [Fintype Y] [DecidableEq I] [DecidableEq B] [DecidableEq Y] in
def kraus (U : Matrix I (B × Y) ℂ) : Matrix (Y × I) B ℂ :=
  Matrix.of fun y b => U y.2 (b,y.1)

omit [Fintype B] [DecidableEq B] [DecidableEq I] [DecidableEq Y] in
theorem kraus_norm (U : Matrix I (B × Y) ℂ) :
    (kraus U)ᴴ * kraus U = matPtrace2 (Uᴴ * U) := by
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply, Fintype.sum_prod_type,matPtrace2,kraus,of_apply]

omit [Fintype I] [DecidableEq B] [DecidableEq Y] [DecidableEq I] in
theorem spectator_entry (U : Matrix I B ℂ) (X : Op (R × B)) (i j : R × I) :
    (((1:Op R) ⊗ₖ U)*X*((1:Op R) ⊗ₖ U)ᴴ) i j =
      ∑ b, ∑ d, U i.2 b * X (i.1,b) (j.1,d) * star (U j.2 d) := by
  simp [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ),Finset.sum_mul,conjTranspose_apply]
  rw [sum_comm]

theorem send_kraus (U : Matrix I (B × Y) ℂ) (ρ : State (R × B))
    (h : (kraus U)ᴴ * kraus U = 1) :
    send (Uᴴ * U) ρ.mat = (pairLeft (via ρ (lift_isometry R h))).mat := by
  ext ⟨r,y⟩ ⟨r',y'⟩ : 1
  rw [pairLeft_mat,via_mat]
  simp only [spectator_entry]
  simp only [send,of_apply,kraus,Matrix.mul_apply,conjTranspose_apply,
    Finset.mul_sum]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset I))]
  simp only [mul_assoc,mul_comm,mul_left_comm]

theorem channel_output (ρ : State (R × B)) {T : Op (B × Y)}
    (hp : T.PosSemidef) (he : matPtrace2 T = 1) :
    ∃ τ : State (R × Y), τ.mat = send T ρ.mat ∧ (left τ).mat = (left ρ).mat ∧
      mutualInfo τ ≤ mutualInfo ρ := by
  obtain ⟨U,hU⟩ := psd_gram hp
  have h : (kraus U)ᴴ * kraus U = 1 := by rw [kraus_norm,hU,he]
  refine ⟨pairLeft (via ρ (lift_isometry R h)), ?_,
    (pairLeft_ref _).trans (via_right_preserves ρ h).1,
    (pairLeft_info _).trans_eq (via_info ρ h)⟩
  exact (send_kraus U ρ h).symm.trans (congrArg (fun T => send T ρ.mat) hU)

omit [Fintype R] [Fintype Y] [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq Y] in
theorem send_fst (T : Op (B × (Y × I))) (X : Op (R × B)) :
    matPtrace2 ((send T X).submatrix (Equiv.prodAssoc R Y I) (Equiv.prodAssoc R Y I)) =
    send (matPtrace2 (T.submatrix (Equiv.prodAssoc B Y I) (Equiv.prodAssoc B Y I))) X := by
  ext a c : 1
  simp only [matPtrace2,send,submatrix_apply,Equiv.prodAssoc_apply,of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end ThermalSeparability
