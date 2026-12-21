import ThermalSeparability.Signals.Device

/-! Local restrictions of a pair of systems. These operations respect
both measurement norms and preserve the prescribed marginals. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]

variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]
  {ρ σ : State (A × B)} {δ ε : ℝ}

def cropSplit (e : C × E ≃ A) (f : D × F ≃ B) : (C × D) × (E × F) ≃ A × B :=
  (weave C E D F).trans (e.prodCongr f)

def crop (ρ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) :=
  left (ρ.relabel (cropSplit e f))

theorem crop_entry (ρ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) (x y : C × D) :
    (crop ρ e f).mat x y = ∑ i, ∑ j,
      ρ.mat (e (x.1,i),f (x.2,j)) (e (y.1,i),f (y.2,j)) := by
  rw [crop,left_mat,State.relabel_mat,matPtrace2,Fintype.sum_prod_type];rfl

theorem crop_mean (ρ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) (M : Op (C × D)) :
    (crop ρ e f).mean M = ρ.mean (includeAt (cropSplit e f) M) := by
  rw [State.mean,crop,left_mat,State.relabel_mat,State.mean]
  exact restrict_pair _ _ _

theorem crop_product (μ : State A) (ν : State B) (e : C × E ≃ A) (f : D × F ≃ B) :
    (crop (μ.prod ν) e f).mat =
      ((left (μ.relabel e)).prod (left (ν.relabel f))).mat := by
  ext x y : 1
  simp only [crop_entry,State.prod_mat,left_mat,State.relabel_mat,matPtrace2,submatrix_apply,
    kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem crop_sep (h : Separable ρ.mat) (e : C × E ≃ A) (f : D × F ≃ B) :
    Separable (crop ρ e f).mat := by
  let U : Op (A × B) →ₗ[ℝ] Op (C × D) := {
    toFun := restrictTo (cropSplit e f)
    map_add' := fun X Y => by
      exact matPtrace2_add (X.submatrix (cropSplit e f) (cropSplit e f))
        (Y.submatrix (cropSplit e f) (cropSplit e f))
    map_smul' := fun t M => by
      erw [←Complex.coe_smul t M,←Complex.coe_smul t (restrictTo (cropSplit e f) M)]
      exact matPtrace2_smul (t:ℂ) (M.submatrix (cropSplit e f) (cropSplit e f)) }
  have he (σ : State (A × B)) : U σ.mat = (crop σ e f).mat := by
    rw [crop,left_mat,State.relabel_mat]; rfl
  have cv : Convex ℝ (U ⁻¹' convexHull ℝ (products C D)) :=
    (convex_convexHull ℝ _).linear_preimage U
  rw [←he]
  apply convexHull_min _ cv h
  rintro _ ⟨μ,ν,rfl⟩
  change Separable (U (μ.prod ν).mat)
  rw [he,crop_product];exact product_separable _ _

theorem crop_left (ρ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) :
    (left (crop ρ e f)).mat = (left ((left ρ).relabel e)).mat := by
  rw [left_mat,left_mat,State.relabel_mat,left_mat]
  ext i j : 1
  simp only [matPtrace2,crop_entry,submatrix_apply]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simpa only [Fintype.sum_prod_type] using
    f.sum_comp (fun b => ρ.mat (e (i,a),b) (e (j,a),b))

theorem crop_right (ρ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) :
    (right (crop ρ e f)).mat = (left ((right ρ).relabel f)).mat := by
  rw [right_mat,left_mat,State.relabel_mat,right_mat]
  ext i j : 1
  simp only [matPtrace1,matPtrace2,crop_entry,submatrix_apply]
  simp_rw [sum_comm (s:=univ (α:=E)) (t:=univ (α:=F))]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simpa only [Fintype.sum_prod_type] using
    e.sum_comp (fun b => ρ.mat (b,f (i,a)) (b,f (j,a)))

theorem dist₁.crop_le (ρ σ : State (A × B)) (e : C × E ≃ A) (f : D × F ≃ B) :
    dist₁ (crop ρ e f) (crop σ e f) ≤ dist₁ ρ σ :=
  (left_le _ _).trans_eq (relabel _ _ _)

theorem Approx.crop (h : Approx ρ ε) (e : C × E ≃ A) (f : D × F ≃ B) :
    Approx (ThermalSeparability.crop ρ e f) ε := by
  obtain ⟨σ,hs,hl,hr,hg⟩ := h
  exact ⟨_,crop_sep hs e f,by rw [crop_left,crop_left,left_mat,left_mat,State.relabel_mat,
    State.relabel_mat,hl],by rw [crop_right,crop_right,left_mat,left_mat,State.relabel_mat,
    State.relabel_mat,hr],(dist₁.crop_le ρ σ e f).trans hg⟩

theorem crop_pt (e : C × E ≃ A) (f : D × F ≃ B) (M : Op (C × D)) :
    ptRight (includeAt (cropSplit e f) M) = includeAt (cropSplit e f) (ptRight M) := by
  ext ⟨x,r⟩ ⟨y,s⟩ : 1
  simp [ptRight,includeAt,onFactor_apply,cropSplit,weave,kroneckerMap_apply,Matrix.one_apply,eq_comm]

theorem crop_admissible (e : C × E ≃ A) (f : D × F ≃ B) {M : Op (C × D)}
    (h : Admissible M) : Admissible (includeAt (cropSplit e f) M) := by
  refine ⟨embed_hermitian _ h.1,(embed_norm _ _).trans h.2.1,?_⟩
  rw [←op_transpose,←pt_eq,crop_pt]
  exact (embed_norm _ _).trans ((op_transpose _).le.trans h.2.2)

theorem PPTApprox.crop (h : PPTApprox ρ ε) (e : C × E ≃ A) (f : D × F ≃ B) :
    PPTApprox (ThermalSeparability.crop ρ e f) ε := by
  obtain ⟨σ,hs,he⟩ := h
  refine ⟨_,crop_sep hs e f,fun M hm => ?_⟩
  have k := he _ (crop_admissible e f hm)
  change evaluation _ (_ - _) ≤ _ at k ⊢
  rw [map_sub,eval_mean,eval_mean,crop_mean,crop_mean]
  rwa [map_sub,eval_mean,eval_mean] at k

theorem SignedTests.crop (h : SignedTests ρ ε) (e : C × E ≃ A) (f : D × F ≃ B) :
    SignedTests (ThermalSeparability.crop ρ e f) ε := by
  intro M hm
  rw [crop_mean]
  have k := h _ (show HermTest (includeAt (cropSplit e f) M) from
    ⟨embed_hermitian _ hm.1,(embed_norm _ _).trans hm.2⟩)
  rw [crop_pt] at k
  exact k.trans (add_le_add (embed_norm _ _) le_rfl)

end ThermalSeparability
