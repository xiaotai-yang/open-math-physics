import JointAreaLaws.PowerCalculus

/-!
The strip functional and its two vertical estimates. Contractivity on the
imaginary axis is for a product in the prescribed order AB then BC.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem left_isometry [Nonempty κ] (A : Op ι) :
    opNorm (matKron A (1:Op κ)) = opNorm A := by
  apply le_antisymm
  · simpa only [opNorm_one,mul_one] using op_kron_le A (1:Op κ)
  obtain ⟨U,V,hu,hv,e⟩ := exists_svd A
  have hi : (1:Op κ) ∈ unitaryGroup κ ℂ := one_mem _
  have h : (1:Op κ) = 1 * diagonal (fun _ => 1) * (1:Op κ)ᴴ := by simp
  rw [e]
  conv_rhs => rw [h,← matKron_mul,← matKron_mul,← matKron_conjTranspose]
  rw [opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),opNorm_mul_unitary_left hu,
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose (matKron_unitary hv hi)),
    opNorm_mul_unitary_left (matKron_unitary hu hi),matKron_diagonal,
    opNorm_diagonal,opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  obtain ⟨j⟩ := ‹Nonempty κ›
  simpa using norm_le_pi_norm (fun p : ι × κ => (singVals A p.1:ℂ)*1) (i,j)

namespace Box
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} {A : Λ.Region}

theorem alg_norm (X : Op (Λ.Basis A)) : ‖Λ.alg A X‖ = ‖X‖ := by
  have h := sx_relabel 0 (matKron X (1:Op (Λ.Basis Aᶜ))) (Λ.split A).symm
  rw [sx_zero,sx_zero,left_isometry] at h
  exact h

theorem reduce_faithful {ρ : State Λ.Config} (hp : ρ.mat.PosDef) (A : Λ.Region) :
    (Λ.reduce ρ A).Faithful := by
  have h : (Λ.onCut A ρ).mat.PosDef := by
    rw [onCut,State.relabel_mat]
    exact matReindex_posDef _ hp
  exact fun i => (posDef_matPtrace2 h).eigenvalues_pos i

namespace Window
variable (W : Λ.Window R b) (ρ : State Λ.Config)

abbrev l := Λ.reduce ρ W.AB
abbrev m := Λ.reduce ρ W.B
abbrev r := Λ.reduce ρ W.BC

theorem marginalL : restrictTo W.el (W.l ρ).mat = (W.m ρ).mat := by
  have e := Λ.reduce_partition ρ W.leftSplit W.disjoint_leftB
  rwa [left_mat,State.relabel_mat] at e

theorem marginalR : restrictTo W.er (W.r ρ).mat = (W.m ρ).mat := by
  have e := Λ.reduce_partition ρ W.rightSplit W.disjoint_rightB
  rwa [left_mat,State.relabel_mat] at e

abbrev leftPow (z : ℂ) := Λ.alg W.AB (cp (W.l ρ) (1-z))
abbrev rightPow (z : ℂ) := Λ.alg W.BC (cp (W.r ρ) (1-z))
abbrev midPow (z : ℂ) := Λ.alg W.B (cp (W.m ρ) (z-1))

def ell (z : ℂ) : TestFn Λ :=
  LinearMap.toContinuousLinearMap ((traceLinearMap Λ.Config ℂ ℂ).comp
    ((LinearMap.mulRight ℂ (W.rightPow ρ z)).comp
      (LinearMap.mulLeft ℂ (W.midPow ρ z * W.leftPow ρ z))))

theorem ell_apply (z : ℂ) (X : Op Λ.Config) :
    W.ell ρ z X = trace (W.midPow ρ z * W.leftPow ρ z * X * W.rightPow ρ z) := rfl

theorem ell_lr (z : ℂ) (L : Op (Λ.Basis W.AB)) (M : Op (Λ.Basis W.BC)) :
    W.ell ρ z (Λ.alg W.AB L * Λ.alg W.BC M) =
    trace (cp (W.m ρ) (z-1) * restrictTo W.el (cp (W.l ρ) (1-z)*L) *
      restrictTo W.er (M*cp (W.r ρ) (1-z))) := by
  rw [ell_apply, midPow,leftPow,rightPow, ← W.incL]
  simp only [Matrix.mul_assoc]
  rw [← map_mul, ← Matrix.mul_assoc (Λ.alg W.AB _),← map_mul,
    ← Matrix.mul_assoc,← map_mul,W.overlap,Matrix.mul_assoc,restrict_mul',Matrix.mul_assoc]

theorem ell_ordered (hp : ρ.mat.PosDef) (t : ℝ) : W.Ordered (W.ell ρ (t*Complex.I)) := by
  intro X Y hx hy nx ny
  obtain ⟨L,rfl⟩ := hx
  obtain ⟨M,rfl⟩ := hy
  have hl : ‖L‖ ≤ 1 := (alg_norm L).symm.trans_le nx
  have hr : ‖M‖ ≤ 1 := (alg_norm M).symm.trans_le ny
  have hm := reduce_faithful hp W.B
  let P := restrictTo W.el (cp (W.l ρ) (1-t*Complex.I)*L)
  let Q := restrictTo W.er (M*cp (W.r ρ) (1-t*Complex.I))
  let B := invRoot (W.m ρ)
  let U := cp (W.m ρ) (t*Complex.I)
  have h₁ : matHsNorm (U*(B*P)) ≤ 1 := by
    rw [matHsNorm_mul_unitary_left (cp_unitary _ hm t)]
    exact hs_partial hm W.el (W.marginalL ρ) _ hl t
  have h₂ : matHsNorm (Q*B) ≤ 1 := hs_partial_right hm W.er (W.marginalR ρ) _ hr t
  have h₃ : B*U*B = cp (W.m ρ) (t*Complex.I-1) := by
    unfold B U invRoot
    rw [cp_mul,cp_mul]
    congr 1;ring
  change ‖W.ell ρ _ (Λ.alg W.AB L * Λ.alg W.BC M)‖ ≤ 1
  rw [ell_lr, ← h₃]
  change ‖trace (B*U*B*P*Q)‖ ≤ 1
  have e : trace (B*U*B*P*Q) = trace (U*(B*P)*(Q*B)) := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (norm_trace_mul_le_hsNorm _ _).trans (mul_le_one₀ h₁ (matHsNorm_nonneg _) h₂)

theorem ell_right (hp : ρ.mat.PosDef) (t : ℝ) (X : Op Λ.Config) :
    ‖W.ell ρ (1+t*Complex.I) X‖ ≤ trNorm X := by
  have h (A : Λ.Region) (s : ℝ) :
      ‖Λ.alg A (cp (Λ.reduce ρ A) (s*Complex.I))‖ ≤ 1 := by
    rw [alg_norm]
    exact (opNorm_unitary (cp_unitary _ (reduce_faithful hp _) s)).le
  have he : (1:ℂ)-(1+t*Complex.I) = ((-t:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [ell_apply,midPow,leftPow,rightPow,he,add_sub_cancel_left,
    trace_mul_cycle,← Matrix.mul_assoc]
  apply (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
  exact mul_le_of_le_one_left (trNorm_nonneg _) (contract (contract (h _ _) (h _ _)) (h _ _))

end Window
end Box
end JointAreaLaws
