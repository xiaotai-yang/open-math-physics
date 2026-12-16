import Gibbs.Cross.Defect

/-! # Data for testing an open parent on a complex Gibbs vector -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}

def perturbed (M : Sample d) (W : Interaction d) :=
  total M.sites M.D + total M.sites W

structure Window (M : Sample d) (W : Interaction d) (T S Z : Region d)
    (R n s : ℕ) (J K ε : ℝ) : Prop where
  movement : Movement d R J K
  pos : 0 < K
  range : RangeOn M.sites M.D R
  incident : Incident M.sites M.D J
  nonneg : 0 ≤ J
  rangeW : RangeOn M.sites W R
  incidentW : Incident M.sites W ε
  eps : 0 ≤ ε
  localSet : S ⊆ M.sites
  inner : T ⊆ S
  outer : Z ⊆ M.sites
  realBuffer : hood M.sites T R ⊆ S
  fullBuffer : hood M.sites S R ⊆ Z
  inserted : Insertions (perturbed M W) n

def Tests (i : S ⊆ M.sites) (W : Interaction d) (n : ℕ)
    (L : Op (Bits S × Bits S) →L[ℂ] ℂ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ T : Op (Bits S × Bits S), ∃ φ : Op (Bits M.sites) →L[ℂ] ℂ,
    Ends φ (perturbed M W) n (a*‖T‖) ∧ ∀ A B : Op (Bits S),
      L (T * difference A B) =
        φ (localOp i A * halfGibbs (perturbed M W) - halfGibbs (perturbed M W) * localOp i B)

lemma flip_time (h : b ∈ Insertion.band) : 1/2-b ∈ Insertion.band :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma flip_cast (b : ℝ) : ((1/2-b:ℝ):ℂ) = 1/2-(b:ℂ) := by push_cast; rfl

end Gibbs.Cross
