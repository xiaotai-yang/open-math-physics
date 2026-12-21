import ThermalSeparability.Recovery.Isometry

/-!
# Full purification and the channel converse

Use row indices for A together with the whole mirror of N. The column
indices are exactly the input and output of the recovery map. In these
coordinates a Kraus operator V acts by right multiplication by Vᵀ.
-/
noncomputable section
namespace ThermalSeparability.Recovery
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {A B G X Y J : Type} [Fintype A] [Fintype B] [Fintype G]
  [Fintype X] [Fintype Y] [Fintype J] [DecidableEq A] [DecidableEq B]
  [DecidableEq G] [DecidableEq X] [DecidableEq Y]

def vector (M : Matrix X Y ℂ) : Matrix (X × Y) Unit ℂ :=
  Matrix.of fun p _ => M p.1 p.2

def pure (M : Matrix X Y ℂ) := gram (vector M)

omit [DecidableEq X] [DecidableEq Y] in
theorem vector_norm (M : Matrix X Y ℂ) : matHsNorm (vector M) = matHsNorm M := by
  simp only [matHsNorm,matHsNormSq_eq_sum,Fintype.sum_prod_type,Fintype.sum_unique,
    vector,of_apply]

omit [DecidableEq X] [DecidableEq Y] [Fintype X] in
theorem pure_trace (M : Matrix X Y ℂ) : matPtrace2 (pure M) = gram M := by
  ext i j : 1
  simp only [matPtrace2,pure,gram,Matrix.mul_apply,Fintype.sum_unique,
    conjTranspose_apply,vector,of_apply]

theorem pure_difference {M N : Matrix X Y ℂ} (h : matHsNorm M = 1) (k : matHsNorm N = 1) :
    trNorm (pure M-pure N) ≤ 2*matHsNorm (M-N) := by
  apply (gram_error _ _).trans_eq
  rw [show vector M-vector N = vector (M-N) from rfl,
    vector_norm,vector_norm,vector_norm,h,k,one_add_one_eq_two]

def full (ρ : State ((A × B) × G)) := pure (retain (ρ.eval sqrt))
def initial (ρ : State ((A × B) × G)) := retainSmall ((left ρ).eval sqrt)

def recover (ρ : State ((A × B) × G)) (V : J → Matrix ((B × G) × G) B ℂ) :=
  ∑ j, pure (initial ρ * (V j)ᵀ)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem trace_preserving (M : Matrix X B ℂ) {V : J → Matrix Y B ℂ}
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    matPtrace2 (∑ j, pure (M * (V j)ᵀ)) = gram M := by
  have e : ∑ j, (V j)ᵀ*(V j)ᵀᴴ = 1 := by
    have k := congrArg Matrix.transpose hV
    rw [transpose_sum,transpose_one] at k
    simp only [transpose_mul] at k
    exact k
  let l : Op (X × Y) →ₗ[ℂ] Op X :=
    ⟨⟨matPtrace2,matPtrace2_add⟩,matPtrace2_smul⟩
  have p (T : J → Op (X × Y)) : matPtrace2 (∑ j, T j) = ∑ j, matPtrace2 (T j) :=
    map_sum l _ _
  rw [p]
  simp_rw [pure_trace,gram,conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc _ _ Mᴴ]
  rw [←Matrix.sum_mul,←Matrix.mul_sum,e,Matrix.mul_one]

theorem converse (ρ : State ((A × B) × G)) {V : J → Matrix ((B × G) × G) B ℂ}
    (hV : ∑ j, (V j)ᴴ * V j = 1) :
    kms ρ ≤ trNorm (full ρ - recover ρ V) := by
  have h : (full ρ).IsHermitian := (posSemidef_mul_conjTranspose_self _).1
  have g : (recover ρ V).IsHermitian := by
    rw [IsHermitian,recover,conjTranspose_sum]
    exact sum_congr rfl fun _ _ => (posSemidef_mul_conjTranspose_self _).1.eq
  have e := ptr2_trace_bound (h.sub g)
  have k (X Y : Op ((A × (A × B)) × ((B × G) × G))) :
      matPtrace2 (X-Y) = matPtrace2 X-matPtrace2 Y := by
    ext i j : 1
    simp [matPtrace2,sum_sub_distrib]
  rw [k,full,pure_trace,recover,trace_preserving _ hV] at e
  exact e

theorem full_recovery (ρ : State ((A × B) × G)) :
    ∃ V : Matrix ((B × G) × G) B ℂ, Vᴴ*V = 1 ∧
      matHsNorm (retain (ρ.eval sqrt)-initial ρ*Vᵀ)^2 ≤ kms ρ ∧
      trNorm (full ρ-pure (initial ρ*Vᵀ)) ≤ 2*√(kms ρ) := by
  letI : Nonempty G := (nonempty_state ρ).map Prod.snd
  letI : Nonempty B := (nonempty_state ρ).map fun i => i.1.2
  let g := Classical.arbitrary G
  have a := (retain_hs _).trans (root_hs ρ)
  have b : matHsNorm (initial ρ) = 1 := (retainSmall_hs _).trans (root_hs _)
  obtain ⟨P,hP,he⟩ := purify _ _ a b (fun i => ((i,g),g))
    (fun _ _ h => congrArg (fun p => p.1.1) h)
  have e := congrArg Matrix.transpose hP
  rw [transpose_mul,transpose_one] at e
  refine ⟨Pᵀ,e,by rw [transpose_transpose];exact he,?_⟩
  rw [transpose_transpose]
  apply (pure_difference a (hs_one_of_gram (gram_iso (initial ρ) hP) b)).trans
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le he) (by norm_num)

end ThermalSeparability.Recovery
