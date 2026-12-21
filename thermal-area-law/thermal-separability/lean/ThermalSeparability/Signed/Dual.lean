import ThermalSeparability.Signed.Convert

/-!
A useful test criterion for a signed comparison. Only scalar
inequalities are needed in the analytic argument. Minimax recovers
one Hermitian comparison matrix that works for every contraction.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]


def HermTest (M : Op A) := M.IsHermitian ∧ ‖M‖ ≤ 1

theorem herm_convex (A : Type) [Fintype A] [DecidableEq A] : Convex ℝ {M : Op A | HermTest M} := by
  rintro X ⟨hX,hx⟩ Y ⟨hY,hy⟩ a b ha hb h
  refine ⟨(hX.smul (show IsSelfAdjoint a from star_trivial _)).add
    (hY.smul (show IsSelfAdjoint b from star_trivial _)),(norm_add_le _ _).trans ?_⟩
  erw [←Complex.coe_smul a X,←Complex.coe_smul b Y]
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
def ptLin (A B : Type) : Op (A × B) →ₗ[ℝ] Op (A × B) where
  toFun := ptRight
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def signedHull (A : Type) [Fintype A] [DecidableEq A] :=
  convexHull ℝ (densities A ∪ (fun X => -X) '' (densities A))

theorem compact_signed (A : Type) [Fintype A] [DecidableEq A] :
    IsCompact (signedHull A) :=
  compact_hull ((compact_densities A).union ((compact_densities A).image continuous_neg))

theorem signedHull_bound {X : Op A} (h : X ∈ signedHull A) :
    X.IsHermitian ∧ trNorm X ≤ 1 := by
  let S := {T : Op A | T.IsHermitian ∧ trNorm T ≤ 1}
  have cv : Convex ℝ S := by
    rintro U ⟨hU,hu⟩ V ⟨hV,hv⟩ a b ha hb e
    refine ⟨(hU.smul (show IsSelfAdjoint a from star_trivial _)).add
      (hV.smul (show IsSelfAdjoint b from star_trivial _)),(trNorm_add_le _ _).trans ?_⟩
    erw [←Complex.coe_smul a U,←Complex.coe_smul b V]
    rw [tr_smul,tr_smul,Complex.norm_real,Complex.norm_real,norm_of_nonneg ha,norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]
  apply convexHull_min _ cv h
  rintro T (⟨ρ,rfl⟩|⟨_,⟨ρ,rfl⟩,rfl⟩)
  · exact ⟨ρ.psd.1,(trNorm_state ρ).le⟩
  · refine ⟨ρ.psd.1.neg,?_⟩
    simpa [trNorm_state] using (tr_smul (-1) ρ.mat).le

theorem signed_max (ρ : State A) {M : Op A} (h : M.IsHermitian) :
    ∃ T ∈ signedHull A, ‖M‖ ≤ evaluation M T := by
  let Y := densities A ∪ (fun X => -X) '' densities A
  have ht : IsCompact Y := (compact_densities A).union ((compact_densities A).image continuous_neg)
  have e : ρ.mat ∈ Y := Or.inl ⟨_,rfl⟩
  obtain ⟨T,hT,g⟩ := ht.exists_isMaxOn ⟨_,e⟩ (evaluation M).continuous_of_finiteDimensional.continuousOn
  have bound (σ : State A) : |(σ.mean M).re| ≤ evaluation M T := by
    have a : evaluation M σ.mat ≤ evaluation M T := g (show σ.mat ∈ Y from Or.inl ⟨_,rfl⟩)
    have b : evaluation M (-σ.mat) ≤ evaluation M T :=
      g (show -σ.mat ∈ Y from Or.inr ⟨_,⟨_,rfl⟩,rfl⟩)
    rw [map_neg,eval_mean] at b
    rw [eval_mean] at a
    exact abs_le.mpr ⟨neg_le.mp b,a⟩
  refine ⟨_,subset_convexHull ℝ Y hT,norm_of_hermitian_tests h ((abs_nonneg _).trans (bound ρ)) ?_⟩
  intro σ
  conv_lhs => rw [←mean_real σ h,Complex.norm_real,Real.norm_eq_abs]
  exact bound σ

def SignedTests (ρ : State (A × B)) (ε : ℝ) :=
  ∀ M : Op (A × B), HermTest M → (ρ.mean M).re ≤ ‖ptRight M‖ + ε

theorem SignedTests.to_comparison {ρ : State (A × B)} {ε : ℝ} (he : 0 ≤ ε)
    (h : SignedTests ρ ε) : Comparison ρ.mat (2*ε) := by
  letI := nonempty_state ρ
  let S := (ptLin A B) '' (signedHull (A × B))
  have hc : IsCompact S := (compact_signed _).image (ptLin A B).continuous_of_finiteDimensional
  have hv : Convex ℝ S := (convex_convexHull ℝ _).linear_image _
  have hn : S.Nonempty := ⟨_,ρ.mat,subset_convexHull ℝ _ (Or.inl ⟨ρ,rfl⟩),rfl⟩
  have pick (M : Op (A × B)) (hm : HermTest M) : ∃ T ∈ S, evaluation M (ρ.mat-T) ≤ ε := by
    obtain ⟨X,hX,k⟩ := signed_max ρ (ptRight_herm hm.1)
    refine ⟨ptRight X,⟨_,hX,rfl⟩,?_⟩
    have b : evaluation M (ptRight X) = evaluation (ptRight M) X := congrArg Complex.re (pt_trace _ _)
    rw [map_sub,b,eval_mean]
    linarith only [h M hm,k]
  obtain ⟨_,⟨T,ht,rfl⟩,g⟩ := minimax S _ hv hc hn (herm_convex _) ρ.mat ε pick
  let D := ptRight T
  obtain ⟨t₁,t₂⟩ := signedHull_bound ht
  have hd : D.IsHermitian := ptRight_herm t₁
  obtain ⟨M,hM,hm,m⟩ := trace_witness (ρ.psd.1.sub hd)
  have k : trNorm (ρ.mat-D) ≤ ε := m.symm.trans_le (g _ ⟨hM,hm⟩)
  have d : trNorm D ≤ 1+ε := by
    have v := tr_triangle D ρ.mat 0
    rw [sub_zero,sub_zero,trNorm_state,tr_reverse D ρ.mat] at v
    linarith
  let a := (1+ε)⁻¹
  have ha : 0 < a := by unfold a;positivity
  have ea : a*(1+ε) = 1 := inv_mul_cancel₀ (by positivity)
  have le : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨(a:ℂ) • D,hd.smul (show IsSelfAdjoint (a:ℂ) by simp [IsSelfAdjoint]),?_,?_,?_⟩
  · apply (tr_triangle ρ.mat D _).trans
    rw [show D - (a:ℂ) • D = ((1-a:ℝ):ℂ) • D by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul],
      tr_smul,Complex.norm_real,norm_of_nonneg (sub_nonneg.mpr le)]
    linarith only [k,ea,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr le)]
  · rw [tr_smul,Complex.norm_real,norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left d ha.le).trans_eq ea
  · change trNorm ((a:ℂ) • T) ≤ 1
    rw [tr_smul,Complex.norm_real,norm_of_nonneg ha.le]
    exact mul_le_one₀ le (trNorm_nonneg _) t₂

end ThermalSeparability
