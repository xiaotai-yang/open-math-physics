import ThermalSeparability.Quantum.Group

/-!
# Information after a local operation

This file covers arbitrary states, including singular ones. The only
entropy inequalities used are the checked strong subadditivity and the
rectangular spectrum identity in Gibbs.Reference.Entropy.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem conditional_all (ρ : State ((R × A) × B)) : 0 ≤ conditional ρ := by
  letI : Nonempty R := (nonempty_state ρ).map (fun i => i.1.1)
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.2)
  letI : Nonempty B := (nonempty_state ρ).map Prod.snd
  have h : (right (ungroup ρ)).mat =
      matPtrace1 (matReindex (Equiv.prodAssoc R A B).symm ρ.mat) := by
    rw [right_mat,ungroup,State.relabel_mat];rfl
  have h' : (right (left ρ)).mat = matPtrace1 (matPtrace2 ρ.mat) := by rw [right_mat,left_mat]
  have hs : S ρ + S (right (left ρ)) ≤ S (left ρ) + S (right (ungroup ρ)) := by
    rw [S_eq_vn ρ,S_vn_of_mat _ (posSemidef_matPtrace1 (posSemidef_matPtrace2 ρ.psd)) h',
      S_vn_of_mat _ (posSemidef_matPtrace2 ρ.psd) (left_mat ρ),
      S_vn_of_mat _ (posSemidef_matPtrace1 (matReindex_posSemidef _ ρ.psd)) h]
    exact strong_subadditivity ρ.psd
  unfold conditional
  linarith

theorem mutual_nonneg (ρ : State (A × B)) : 0 ≤ mutualInfo ρ := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  letI : Nonempty B := (nonempty_state ρ).map Prod.snd
  exact sub_nonneg.mpr (subadditivity ρ)

theorem mi_congr {ρ σ : State (R × A)} (h : ρ.mat = σ.mat) :
    mutualInfo ρ = mutualInfo σ := by
  have hl : (left ρ).mat = (left σ).mat := by rw [left_mat,left_mat,h]
  have hr : (right ρ).mat = (right σ).mat := by rw [right_mat,right_mat,h]
  rw [mutualInfo,mutualInfo,S_congr hl,S_congr hr,S_congr h]

def onRight (ρ : State (R × A)) (e : B ≃ A) : State (R × B) :=
  ρ.relabel ((Equiv.refl _).prodCongr e)

theorem onRight_left (ρ : State (R × A)) (e : B ≃ A) :
    (left (onRight ρ e)).mat = (left ρ).mat := by
  rw [left_mat,left_mat,onRight,State.relabel_mat]
  ext i j : 1
  exact e.sum_comp (fun b => ρ.mat (i,b) (j,b))

theorem onRight_right (ρ : State (R × A)) (e : B ≃ A) :
    (right (onRight ρ e)).mat = ((right ρ).relabel e).mat := by
  rw [right_mat,onRight,State.relabel_mat,State.relabel_mat,right_mat]
  rfl

theorem onRight_info (ρ : State (R × A)) (e : B ≃ A) :
    mutualInfo (onRight ρ e) = mutualInfo ρ := by
  rw [mutualInfo,S_congr (onRight_left _ _),S_congr (onRight_right _ _),
      S_relabel,onRight,S_relabel];rfl

def pairLeft (ρ : State (R × A × B)) : State (R × A) :=
  left (ρ.relabel (Equiv.prodAssoc R A B))

def pairRight (ρ : State (R × A × B)) : State (R × B) :=
  pairLeft (onRight ρ (Equiv.prodComm B A))

theorem pairLeft_mat (ρ : State (R × A × B)) (i j : R × A) :
    (pairLeft ρ).mat i j = ∑ k, ρ.mat (i.1,i.2,k) (j.1,j.2,k) := by
  rw [pairLeft,left_mat,State.relabel_mat]
  rfl

theorem pairRight_mat (ρ : State (R × A × B)) (i j : R × B) :
    (pairRight ρ).mat i j = ∑ k, ρ.mat (i.1,k,i.2) (j.1,k,j.2) := by
  rw [pairRight,pairLeft_mat,onRight,State.relabel_mat]
  rfl

theorem pairLeft_info (ρ : State (R × A × B)) :
    mutualInfo (pairLeft ρ) ≤ mutualInfo ρ := by
  let σ := ρ.relabel (Equiv.prodAssoc R A B)
  have h : ungroup σ = ρ := State.relabel_cancel _ _
  have hh := (mi_chain σ).1
  rw [h] at hh
  exact (le_add_of_nonneg_right (conditional_all σ)).trans_eq hh.symm

theorem pairRight_info (ρ : State (R × A × B)) :
    mutualInfo (pairRight ρ) ≤ mutualInfo ρ :=
  (pairLeft_info _).trans_eq (onRight_info ρ _)

theorem pairLeft_ref (ρ : State (R × A × B)) : (left (pairLeft ρ)).mat = (left ρ).mat := by
  rw [left_mat,left_mat]
  ext i j : 1
  simp only [matPtrace2, pairLeft_mat, Fintype.sum_prod_type]

theorem pairRight_ref (ρ : State (R × A × B)) : (left (pairRight ρ)).mat = (left ρ).mat :=
  (pairLeft_ref _).trans (onRight_left _ _)

section Isometry

def via (ρ : State A) {V : Matrix B A ℂ} (hv : Vᴴ*V = 1) : State B :=
  State.ofMatrix (V * ρ.mat * Vᴴ) (ρ.psd.mul_mul_conjTranspose_same V)
    (by rw [trace_mul_cycle,hv,one_mul,ρ.trace_mat])

theorem via_mat (ρ : State A) {V : Matrix B A ℂ} (hv : Vᴴ*V = 1) :
    (via ρ hv).mat = V * ρ.mat * Vᴴ := State.ofMatrix_mat _ _ _

theorem via_entropy (ρ : State A) {V : Matrix B A ℂ} (hv : Vᴴ*V = 1) :
    S (via ρ hv) = S ρ := by
  let T := V * ρ.eval sqrt
  have ha : (via ρ hv).mat = T * Tᴴ := by
    rw [via_mat]
    unfold T
    rw [conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc V _ (ρ.eval sqrt),root_sq]
  have hb : ρ.mat = Tᴴ * T := by
    unfold T
    rw [conjTranspose_mul,root_star,← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V,hv,
      Matrix.mul_one,root_sq]
  exact (S_vn_of_mat _ (posSemidef_mul_conjTranspose_self T) ha).trans
    ((vnEntropy_mul_conjTranspose_eq_conjTranspose_mul T).trans
      (S_vn_of_mat ρ (posSemidef_conjTranspose_mul_self T) hb).symm)

variable {V : Matrix B A ℂ}

omit [Fintype A] [DecidableEq B] in
theorem lift_isometry (R : Type) [DecidableEq R] [Fintype R] (hv : Vᴴ * V = 1) :
    ((1 : Op R) ⊗ₖ V)ᴴ * ((1 : Op R) ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hv,one_mul,
    one_kronecker_one]

theorem via_right_mean (ρ : State (R × A)) (hv : Vᴴ * V = 1)
    (X : Op R) (Y : Op B) :
    (via ρ (lift_isometry R hv)).mean (X ⊗ₖ Y) =
      ρ.mean (X ⊗ₖ (Vᴴ * Y * V)) := by
  rw [State.mean,via_mat,conjTranspose_kronecker,conjTranspose_one,Matrix.mul_assoc,trace_mul_cycle,
    ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,trace_mul_comm]
  rfl

theorem via_right_preserves (ρ : State (R × A)) (hv : Vᴴ * V = 1) :
    (left (via ρ (lift_isometry R hv))).mat = (left ρ).mat ∧
    (right (via ρ (lift_isometry R hv))).mat = (via (right ρ) hv).mat := by
  constructor
  · apply State.mat_ext
    intro X
    rw [left_mean,via_right_mean ρ hv,Matrix.mul_one,hv,left_mean]
  · apply State.mat_ext
    intro Y
    rw [right_mean,via_right_mean ρ hv,← right_mean,State.mean,State.mean,via_mat,Matrix.mul_assoc V,Matrix.mul_assoc V,
      trace_mul_comm V]
    simp only [Matrix.mul_assoc]

theorem via_info (ρ : State (R × A)) (hv : Vᴴ * V = 1) :
    mutualInfo (via ρ (lift_isometry R hv)) = mutualInfo ρ := by
  rw [mutualInfo,mutualInfo,S_congr (via_right_preserves ρ hv).1,
    S_congr (via_right_preserves ρ hv).2,via_entropy,via_entropy]

end Isometry
end ThermalSeparability
