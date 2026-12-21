import ThermalSeparability.Quantum.Append

/-!
# Two analytic overlaps

The conditional profile gives the error of the rotated insertion.
The product profile measures the cost of replacing a rotation by the
two rotations on opposite sides of a cut.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem recover_path {ρ : State ((A × B) × G)} (hp : ρ.Faithful) :
    PowerPath ρ (recovered ρ) (S (right (ungroup ρ)) + -S (right (left ρ)) + S (left ρ)) := by
  have ht := PowerPath.pos (tailOp A B G) (faithful_right (faithful_ungroup hp)) (mean_tail ρ)
  have hb := PowerPath.neg ((fstOp (A × B) G).comp (sndOp A B))
    (faithful_right (faithful_left hp)) (ρ := ρ)
    (fun X => (mean_fst ρ (sndOp A B X)).trans (mean_snd (left ρ) _))
  have ha := PowerPath.pos (fstOp (A × B) G) (faithful_left hp) (mean_fst ρ)
  have e : recovered ρ = fun z =>
      tailOp A B G (cp (right (ungroup ρ)) z) *
      ((fstOp (A × B) G).comp (sndOp A B)) (cp (right (left ρ)) (-z)) *
      fstOp (A × B) G (cp (left ρ) z) := by
    funext z
    rw [recovered, rotatedInsert, map_mul,tail_middle]
    rfl
  rw [e]
  exact (ht.mul hb).mul ha

theorem conditional_profile {ρ : State ((A × B) × G)} (hp : ρ.Faithful) :
    Profile (test ρ (recovered ρ)) (conditional ρ) := by
  have h := (recover_path hp).profile hp (fun u => recovered_hs hp (edge_re u))
  convert h using 1
  unfold conditional
  ring

theorem conditional_nonneg {ρ : State ((A × B) × G)} (hp : ρ.Faithful) :
    0 ≤ conditional ρ := (conditional_profile hp).total_nonneg

theorem edge_error {ρ : State ((A × B) × G)} (hp : ρ.Faithful) (t : ℝ) :
    matHsNorm (cp ρ (edge t) - recovered ρ (edge t)) ^ 2 =
      2 * (1 - (test ρ (recovered ρ) (edge t)).re) := by
  rw [hs_diff_unit _ _ (cp_half_hs ρ (edge_re t)) (recovered_hs hp (edge_re t)),
    test,cp_complement _ (edge_re t)]

def rotatedDistance (ρ : State ((A × B) × G)) (t : ℝ) :=
  trNorm (gram (retain (cp ρ (edge t))) - gram (retainSmall (cp (left ρ) (edge t))))

theorem rotated_bound {ρ : State ((A × B) × G)} (hp : ρ.Faithful) (t : ℝ) :
    rotatedDistance ρ t ≤ 2 * matHsNorm (cp ρ (edge t) - recovered ρ (edge t)) := by
  rw [rotatedDistance, ← recovered_gram hp (edge_re t)]
  apply (gram_error _ _).trans
  rw [← retain_sub,retain_hs,retain_hs,retain_hs,cp_half_hs ρ (edge_re t),
    recovered_hs hp (edge_re t),one_add_one_eq_two]

def separate (ρ : State (A × B)) (z : ℂ) :=
  cp (left ρ) z ⊗ₖ cp (right ρ) z

theorem separate_path {ρ : State (A × B)} (hp : ρ.Faithful) :
    PowerPath ρ (separate ρ) (S (left ρ) + S (right ρ)) := by
  have h := (PowerPath.pos _ (faithful_left hp) (mean_fst ρ)).mul
    (PowerPath.pos _ (faithful_right hp) (mean_snd ρ))
  simp only [fst_snd] at h
  exact h

theorem separate_unit {ρ : State (A × B)} (hp : ρ.Faithful) (t : ℝ) :
    separate ρ (axis t) ∈ unitaryGroup (A × B) ℂ :=
  (separate_path hp).unit t

theorem separate_hs (ρ : State (A × B)) (t : ℝ) :
    matHsNorm (separate ρ (edge t)) = 1 := by
  have he : star (edge t) + edge t = 1 := by apply Complex.ext <;> norm_num
  rw [matHsNorm,matHsNormSq,matInner,separate,conjTranspose_kronecker,
    ← mul_kronecker_mul,cp_star,cp_star,cp_mul,cp_mul,he,cp_one,cp_one,trace_kronecker,
    State.trace_mat,State.trace_mat,one_mul,Complex.one_re,sqrt_one]

theorem mutual_profile {ρ : State (A × B)} (hp : ρ.Faithful) :
    Profile (test ρ (separate ρ)) (mutualInfo ρ) :=
  (separate_path hp).profile hp (separate_hs ρ)

theorem mi_nonneg {ρ : State (A × B)} (hp : ρ.Faithful) :
    0 ≤ mutualInfo ρ := (mutual_profile hp).total_nonneg

theorem mi_chain (ρ : State ((A × B) × G)) :
    mutualInfo (ungroup ρ) = mutualInfo (left ρ) + conditional ρ ∧
      mutualInfo ρ = mutualInfo (right (ungroup ρ)) + conditional ρ := by
  have h : (left (ungroup ρ)).mat = (left (left ρ)).mat := by
    ext i j : 1
    simp only [left_mat,ungroup,State.relabel_mat,matPtrace2,
      submatrix_apply,Fintype.sum_prod_type]
    rfl
  have k : (right (right (ungroup ρ))).mat = (right ρ).mat := by
    ext i j : 1
    simp only [right_mat,ungroup,State.relabel_mat,matPtrace1,
      submatrix_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    rfl
  simp only [mutualInfo,conditional,S_congr h,S_congr k,S_congr (same_middle ρ)]
  rw [ungroup,S_relabel]
  constructor <;> ring

theorem conditional_le_smaller {ρ : State ((A × B) × G)} (hp : ρ.Faithful) :
    conditional ρ ≤ smallerInfo ρ := by
  rw [smallerInfo,(mi_chain ρ).1,(mi_chain ρ).2]
  exact le_min (le_add_of_nonneg_left (mi_nonneg (faithful_left hp)))
    (le_add_of_nonneg_left (mi_nonneg (faithful_right (faithful_ungroup hp))))

end ThermalSeparability
