import ThermalSeparability.Recovery.Basic

/-!
# Canonical comparison gives a physical isometry

An emission keeps the old memory B. The output is a physical G and
its mirror. No register in the reference A is changed.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

omit [DecidableEq A] [DecidableEq B] in
theorem gram_trace_one {X : Matrix A B ℂ} (h : matHsNorm X = 1) :
    (gram X).trace = 1 := by
  rw [← trace_real (show (gram X).IsHermitian from (posSemidef_mul_conjTranspose_self X).1),gram_trace,h,one_pow,Complex.ofReal_one]

def vectorState (X : Matrix A B ℂ) (h : matHsNorm X = 1) : State A :=
  State.ofMatrix (gram X) (posSemidef_mul_conjTranspose_self X) (gram_trace_one h)

omit [DecidableEq B] in
theorem vector_mat (X : Matrix A B ℂ) (h : matHsNorm X = 1) :
    (vectorState X h).mat = gram X := State.ofMatrix_mat _ _ _

omit [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G] in
def doubled (X : Op ((A × B) × G)) : Matrix (A × B × G × G) (A × B) ℂ :=
  Matrix.of fun i j => X ((i.1,i.2.1),i.2.2.1) (j,i.2.2.2)

def reshape {A B G : Type} (X : Matrix (A × B × G × G) (A × B) ℂ) :
    Matrix (A × (A × B)) ((B × G) × G) ℂ :=
  Matrix.of fun i j => X (i.1,j.1.1,j.1.2,j.2) i.2

omit [DecidableEq A] [DecidableEq B] [DecidableEq G] in
theorem reshape_hs (X : Matrix (A × B × G × G) (A × B) ℂ) :
    matHsNorm (reshape X) = matHsNorm X := by
  let e : (A × (A × B)) × ((B × G) × G) ≃ (A × B × G × G) × (A × B) :=
    ⟨fun p => ((p.1.1,p.2.1.1,p.2.1.2,p.2.2),p.1.2),
     fun p => ((p.1.1,p.2),((p.1.2.1,p.1.2.2.1),p.1.2.2.2)),fun _ => rfl,fun _ => rfl⟩
  unfold matHsNorm
  rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  exact congrArg sqrt (by
    simpa only [Fintype.sum_prod_type] using e.sum_comp fun ij => ‖X ij.1 ij.2‖^2)

omit [DecidableEq A] [DecidableEq B] [DecidableEq G] in
theorem doubled_hs (X : Op ((A × B) × G)) : matHsNorm (doubled X) = matHsNorm X :=
  (reshape_hs _).symm.trans (retain_hs _)

def wide (ρ : State ((A × B) × G)) :=
  vectorState (doubled (ρ.eval sqrt)) ((doubled_hs _).trans (root_hs _))

theorem wide_mat (ρ : State ((A × B) × G)) :
    (wide ρ).mat = gram (doubled (ρ.eval sqrt)) := vector_mat _ _

theorem wide_old (ρ : State ((A × B) × G)) :
    (pairLeft (wide ρ)).mat = (left ρ).mat := by
  have he : ρ.mat = ρ.eval sqrt * (ρ.eval sqrt)ᴴ := by rw [root_star,root_sq]
  rw [left_mat,he]
  ext i j : 1
  rw [pairLeft_mat,wide_mat]
  simp only [matPtrace2,gram, Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,doubled,of_apply]
  exact sum_congr rfl fun _ _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

def asMap {B G : Type} (P : Matrix B ((B × G) × G) ℂ) : Matrix (B × G × G) B ℂ :=
  Matrix.of fun i j => P j ((i.1,i.2.1),i.2.2)

omit [DecidableEq G] in
theorem asMap_iso (P : Matrix B ((B × G) × G) ℂ) (h : P*Pᴴ = 1) :
    (asMap P)ᴴ * asMap P = 1 := by
  ext i j : 1
  have he := congrArg (fun X => X j i) h
  simp only [Matrix.mul_apply,conjTranspose_apply,asMap,of_apply,Fintype.sum_prod_type,
    Matrix.one_apply] at he ⊢
  simpa only [eq_comm,mul_comm] using he

omit [DecidableEq G] [Fintype G] [DecidableEq B] in
theorem reshape_mul (P : Matrix B ((B × G) × G) ℂ) (X : Op (A × B)) :
    reshape (((1:Op A) ⊗ₖ asMap P) * X) = retainSmall X * P := by
  ext ⟨i,n⟩ ⟨⟨b,g⟩,k⟩ : 1
  simp [reshape,retainSmall,asMap,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,mul_comm]

omit [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G] in
theorem reshape_sub (X : Op ((A × B) × G)) (Y : Matrix (A × B × G × G) (A × B) ℂ) :
    reshape (doubled X - Y) = retain X - reshape Y := rfl

/-- The explicit vector-error statement supplied by Uhlmann. -/
theorem vector_recovery (ρ : State ((A × B) × G)) :
    ∃ V : Matrix (B × G × G) B ℂ, Vᴴ*V = 1 ∧
      matHsNorm (doubled (ρ.eval sqrt) - ((1:Op A) ⊗ₖ V) * (left ρ).eval sqrt)^2 ≤ kms ρ := by
  letI : Nonempty G := (nonempty_state ρ).map Prod.snd
  letI : Nonempty B := (nonempty_state ρ).map fun i => i.1.2
  let g := Classical.arbitrary G
  obtain ⟨P,hP,h⟩ := purify (retain (ρ.eval sqrt)) (retainSmall ((left ρ).eval sqrt))
    ((retain_hs _).trans (root_hs _)) ((retainSmall_hs _).trans (root_hs _))
    (fun b => ((b,g),g)) (fun _ _ he => congrArg (fun x => x.1.1) he)
  refine ⟨asMap P,asMap_iso _ hP,?_⟩
  rw [← reshape_hs,reshape_sub,reshape_mul]
  exact h

theorem memory_recovery (ρ : State ((A × B) × G)) :
    ∃ (V : Matrix (B × G × G) B ℂ) (hv : Vᴴ * V = 1),
    dist₁ (wide ρ) (via (left ρ) (lift_isometry A hv)) ≤ 2 * √(kms ρ) := by
  obtain ⟨V,hv,he⟩ := vector_recovery ρ
  refine ⟨V,hv,?_⟩
  let Q := ((1:Op A) ⊗ₖ V) * (left ρ).eval sqrt
  have hh : (via (left ρ) (lift_isometry A hv)).mat = gram Q := by
    rw [via_mat,gram,show Q = _ from rfl,conjTranspose_mul,root_star,
      ←Matrix.mul_assoc,Matrix.mul_assoc _ ((left ρ).eval sqrt) ((left ρ).eval sqrt),root_sq]
  have hn : matHsNorm Q = 1 := by
    have h : matHsNorm Q ^ 2 = 1 := by
      rw [←gram_trace,←hh,State.trace_mat,Complex.one_re]
    nlinarith [matHsNorm_nonneg Q]
  rw [dist₁,wide_mat,hh]
  apply (gram_error _ _).trans
  rw [hn,doubled_hs,root_hs,one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le he) (by norm_num)

end ThermalSeparability
