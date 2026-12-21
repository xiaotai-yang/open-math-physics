import JointAreaLaws.Slope

/-! Interpolate a single product before summing over its decomposition.
Real time stays fixed in the interpolation of the product. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unitBall.op {x : ℝ} {A : Op ι} (h : unitBall x A) (hx : 0 ≤ x) : ‖A‖ ≤ 1 := by
  rcases hx.eq_or_lt with e|e
  · rw [← e,unitBall_iff,sx_zero] at h; exact h
  rw [unitBall_iff,sx_pos e] at h
  have hs := schatten_sum_le (show 0 < 1/x by positivity) h
  obtain ⟨U,V,hu,hv,he⟩ := exists_svd A
  change opNorm _ ≤ _
  rw [he,opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),opNorm_mul_unitary_left hu,
    opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Complex.norm_real,Real.norm_of_nonneg (singVals_nonneg A i)]
  have h₁ : singVals A i ^ (1/x) ≤ 1 := (single_le_sum
    (f := fun j => singVals A j ^ (1/x))
    (fun _ _ => rpow_nonneg (singVals_nonneg _ _) _) (mem_univ i)).trans hs
  exact le_of_not_gt fun h' => (Real.one_lt_rpow h' (by positivity : (0:ℝ)<1/x)).not_ge h₁

theorem trace_op (X : Op ι) : ‖trace X‖ ≤ Fintype.card ι * ‖X‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => Gibbs.entry_le_norm X i i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

namespace Box
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (A : Λ.Region)

def joined (L : Op (Λ.Basis A)) (M : Op (Λ.Basis Aᶜ)) : Op Λ.Config := Λ.alg A L * Λ.alg Aᶜ M

theorem joined_eq (L : Op (Λ.Basis A)) (M : Op (Λ.Basis Aᶜ)) :
    joined A L M = (matKron L M).submatrix (Λ.split A).symm (Λ.split A).symm := by
  have he : Λ.across A (Λ.alg Aᶜ M) = matKron (1 : Op (Λ.Basis A)) M := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change Λ.lift Aᶜ M (Λ.split A (a,b)) (Λ.split A (c,d)) = _
    rw [Λ.split_swap a b,Λ.split_swap c d]
    simp [lift,matKron,kroneckerMap_apply,one_apply,mul_comm]
  have h : Λ.alg Aᶜ M = (matKron (1:Op (Λ.Basis A)) M).submatrix
      (Λ.split A).symm (Λ.split A).symm := by
    rw [← he]; ext i j; simp [across]
  rw [joined,h]
  change (matKron L (1:Op (Λ.Basis Aᶜ))).submatrix _ _ * _ = _
  rw [submatrix_mul_equiv,matKron_mul,mul_one,one_mul]

theorem joined_entire {L : ℂ → Op (Λ.Basis A)} {M : ℂ → Op (Λ.Basis Aᶜ)}
    (hl : Entire L) (hm : Entire M) : Entire (fun z => joined A (L z) (M z)) := by
  intro i j
  simp only [joined_eq,submatrix_apply]
  exact (hl.kron hm) _ _

namespace Window
variable (W : Λ.Window R b) (ρ : State Λ.Config)

theorem ell_bound (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1)
    (X : Op Λ.Config) (hx : ‖X‖ ≤ 1) :
    ‖W.ell ρ z X‖ ≤ Fintype.card Λ.Config * ‖cp (W.m ρ) (-1)‖ := by
  have ha : 0 ≤ (1-z).re := by simpa
  have hl : ‖W.leftPow ρ z‖ ≤ 1 := (alg_norm _).trans_le ((cp_ball _ ha).op ha)
  have hr : ‖W.rightPow ρ z‖ ≤ 1 := (alg_norm _).trans_le ((cp_ball _ ha).op ha)
  have hm : ‖W.midPow ρ z‖ ≤ ‖cp (W.m ρ) (-1)‖ := by
    rw [midPow,alg_norm,sub_eq_add_neg,← cp_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball _ hz).op hz))
  rw [ell_apply]
  apply (trace_op _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (contract hl (contract hx hr))).trans hm)

def mixedTest (t : ℝ) (L : Op (Λ.Basis W.A)) (M : Op (Λ.Basis W.BC)) : TestFn Λ :=
  (W.ell ρ (t*Complex.I)).comp
    (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ (joined W.A L M)))

theorem mixedTest_apply (t : ℝ) (L : Op (Λ.Basis W.A)) (M : Op (Λ.Basis W.BC)) (U : Op Λ.Config) :
    W.mixedTest ρ t L M U = W.ell ρ (t*Complex.I) (U * joined W.A L M) := rfl

theorem mixed_ordered (hp : ρ.mat.PosDef) (t : ℝ) (L : Op (Λ.Basis W.A)) (M : Op (Λ.Basis W.BC))
    (hl : ‖L‖ ≤ 1) (hm : ‖M‖ ≤ 1) : W.Ordered (W.mixedTest ρ t L M) := by
  intro U V hu hv nu nv
  have hL : Λ.Supported W.A (Λ.alg W.A L) := ⟨L,rfl⟩
  have hM : Λ.Supported W.BC (Λ.alg W.BC M) := ⟨M,rfl⟩
  have hA : W.A ⊆ W.AB := fun _ hi => mem_compl.mpr (disjoint_left.mp W.disjoint hi)
  rw [mixedTest_apply,joined]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc U V, ← hL.comm hv disjoint_compl_right,
    ← Matrix.mul_assoc U _ V, Matrix.mul_assoc]
  exact W.ell_ordered ρ hp t (U*Λ.alg W.A L) (V*Λ.alg W.BC M) (hu.mul (hL.mono hA)) (hv.mul hM)
    (contract nu ((alg_norm L).trans_le hl)) (contract nv ((alg_norm M).trans_le hm))

theorem mixed_entire (X : Op Λ.Config) (t : ℝ)
    {L : ℂ → Op (Λ.Basis W.A)} {M : ℂ → Op (Λ.Basis W.BC)}
    (hl : Entire L) (hm : Entire M) :
    Differentiable ℂ (fun z => W.ell ρ (z+t*Complex.I) (X * joined W.A (L z) (M z))) := by
  have aux (Z : Λ.Region) (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
      Entire (fun z => Λ.alg Z (cp (Λ.reduce ρ Z) (g z))) := by
    intro i j
    simp only [alg,onFactor_apply,submatrix_apply,kroneckerMap_apply]
    exact (((curve_entire _ _ _) _ _).comp hg).mul (differentiable_const _)
  have h₁ := aux W.B (fun z => z+t*Complex.I-1) (by fun_prop)
  have h₂ := aux W.AB (fun z => 1-(z+t*Complex.I)) (by fun_prop)
  have h₃ := aux W.BC (fun z => 1-(z+t*Complex.I)) (by fun_prop)
  exact (((h₁.mul h₂).mul ((Entire.const X).mul (joined_entire _ hl hm))).mul h₃).trace

set_option maxHeartbeats 400000 in
theorem mixed_unit (hp : ρ.mat.PosDef) (t : ℝ) (X : Op Λ.Config) (hx : ‖X‖ ≤ 1)
    {K : ℝ} (hk : 1 ≤ K) (ho : ∀ f : TestFn Λ, W.Ordered f → ‖f X‖ ≤ K)
    {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (L : Test (1/x) (Λ.Basis W.A))
    (M : Test (1/x) (Λ.Basis W.BC)) :
    ‖W.ell ρ (x+t*Complex.I) (X * joined W.A L.val M.val)‖ ≤ K := by
  obtain ⟨F,hf,ef,bf⟩ := interpolate_test h0 L
  obtain ⟨G,hg,eg,bg⟩ := interpolate_test h0 M
  let g := fun z : ℂ => W.ell ρ (z+t*Complex.I) (X * joined W.A (F z) (G z))
  have hd : Differentiable ℂ g := W.mixed_entire ρ X t hf hg
  have hb : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) := by
    refine ⟨Fintype.card Λ.Config * ‖cp (W.m ρ) (-1)‖,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change z.re ∈ Set.Icc (0:ℝ) 1 at hz
    have e : (z+t*Complex.I).re = z.re := by simp
    exact W.ell_bound ρ _ (e.symm ▸ hz.1) (e.symm ▸ hz.2) _
      (contract hx (contract ((alg_norm _).trans_le ((bf z hz.1).op hz.1))
        ((alg_norm _).trans_le ((bg z hz.1).op hz.1))))
  have left (z : ℂ) (hz : z.re = 0) : ‖g z‖ ≤ K := by
    have he : z + t*Complex.I = ↑(z.im+t)*Complex.I := by
      apply Complex.ext <;> simp [hz]
    unfold g
    rw [he]
    have hn := hz.ge
    rw [← mixedTest_apply]
    exact ho _ (W.mixed_ordered ρ hp (z.im+t) (F z) (G z) ((bf z hn).op hn) ((bg z hn).op hn))
  have right (z : ℂ) (hz : z.re = 1) : ‖g z‖ ≤ K := by
    have he : z + t*Complex.I = 1+↑(z.im+t)*Complex.I := by
      apply Complex.ext <;> simp [hz]
    have hn : 0 ≤ z.re := hz.symm ▸ zero_le_one
    have ha := (unitBall_iff _ _).mp (unitBall.kron hn (bf z hn) (bg z hn))
    rw [hz,sx_one] at ha
    unfold g
    rw [he]
    apply (W.ell_right ρ hp _ _).trans
    apply (trNorm_mul_le_opNorm_mul_trNorm _ _).trans
    apply le_trans _ hk
    refine mul_le_one₀ hx (trNorm_nonneg _) ?_
    rw [joined_eq,← sx_one,sx_relabel,sx_one]
    exact ha
  have hmem : (x:ℂ) ∈ verticalClosedStrip 0 1 := ⟨h0.le,h1⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' g hmem hd.diffContOnCl hb left right
  unfold g at h
  rw [ef,eg,← Real.rpow_add (zero_lt_one.trans_le hk),sub_add_cancel,rpow_one] at h
  exact h

end Window
end Box
end JointAreaLaws
