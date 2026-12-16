import Gibbs.Entropy.Pinching
import Gibbs.Entropy.Product
import Gibbs.CKG.Positive
import Gibbs.Locality.Twirl

/-!
# Qubit replacements in the presence of a memory

All identities hold block by block, including the off-diagonal blocks.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma block_ext {A B : Op (ι × κ)}
    (h : ∀ a b : κ, blockMap a b A = blockMap a b B) : A = B := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  exact congrArg (fun C : Op ι => C i j) (h a b)

lemma amplify_mul (L T : Generator ι) : amplify (L*T) κ = amplify L κ * amplify T κ := by
  apply ContinuousLinearMap.ext
  intro A
  apply block_ext
  intro a b
  rw [ContinuousLinearMap.mul_apply,amplify_block,amplify_block,amplify_block,
    ContinuousLinearMap.mul_apply]

lemma amplify_relaxer (P : Generator ι) (r : ℝ) :
    amplify (relaxer r P) κ = relaxer r (amplify P κ) := by
  apply ContinuousLinearMap.ext
  intro A
  apply block_ext
  intro a b
  simp only [relaxer,amplify_block,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_smul,map_sub]

lemma amplify_pinch (U : Op ι) :
    amplify (pinch U) κ = pinch (U ⊗ₖ (1 : Op κ)) := by
  apply ContinuousLinearMap.ext
  intro A
  apply block_ext
  intro a b
  rw [amplify_block,pinch_apply,pinch_apply,map_smul,map_add,block_right,block_left]

lemma amplify_pinch_reset {U : Op ι} (h : U.IsHermitian) (u : U*U = 1) :
    Reset (amplify (pinch U) κ) := by
  rw [amplify_pinch]
  apply pinch_reset
  · rw [IsHermitian,conjTranspose_kronecker,h.eq,conjTranspose_one]
  · rw [← mul_kronecker_mul,u,one_mul,one_kronecker_one]

variable {α : Type*} [DecidableEq α] {Λ : Finset α}

lemma twirl_mul (x : Λ) :
    twirl x = pinch (onsite Λ (x,2)) * pinch (onsite Λ (x,0)) := rfl

theorem qubit_reset (x : Λ) : Reset (amplify (twirl x) κ) := by
  rw [twirl_mul,amplify_mul]
  refine (amplify_pinch_reset (onsite_hermitian _ _) (onsite_square _ _)).comp
    (amplify_pinch_reset (onsite_hermitian _ _) (onsite_square _ _)) ?_
  show _ * _ = _ * _
  rw [← amplify_mul,← amplify_mul,
    (commute_pinches (Or.inr (onsite_anti x))).eq]

lemma twirl_commutes (x y : Λ) : Commute (twirl x) (twirl y) := by
  by_cases h : x = y
  · subst x
    exact Commute.refl _
  have k (a b : Axis) : Commute (pinch (onsite Λ (x,a))) (pinch (onsite Λ (y,b))) :=
    commute_pinches (Or.inl (onsite_commute (fun p => h (Subtype.ext p)) _ _))
  rw [twirl_mul,twirl_mul]
  exact ((k 2 2).mul_right (k 2 0)).mul_left ((k 0 2).mul_right (k 0 0))

lemma qubit_commute (x y : Λ) :
    Commute (amplify (twirl x) κ) (amplify (twirl y) κ) := by
  show _ * _ = _ * _
  rw [← amplify_mul, ← amplify_mul, (twirl_commutes x y).eq]

end Gibbs
