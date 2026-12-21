import ThermalSeparability.Separable.Crop

/-! Stability under relabeling, exchanging laboratories, and trace
errors incurred before the exact repair. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]

variable {D F : Type} [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]
  {ρ σ : State (A × B)} {δ ε : ℝ}

theorem Approx.congr (h : Approx ρ ε) (e : ρ.mat = σ.mat) : Approx σ ε := by
  obtain ⟨τ,g,a,b,k⟩ := h
  exact ⟨τ,g,by rw [a,left_mat,left_mat,e],by rw [b,right_mat,right_mat,e],by rwa [←e]⟩

theorem Approx.flip (h : Approx ρ ε) : Approx (flipState ρ) ε := by
  obtain ⟨τ,g,a,b,k⟩ := h
  refine ⟨flipState τ,?_,by rw [flip_left,flip_left,b],by rw [flip_right,flip_right,a],
    (dist₁.relabel _ _ _).trans_le k⟩
  rw [flipState,State.relabel_mat]
  exact swap_sep g

theorem PPTApprox.congr (h : PPTApprox ρ ε) (e : ρ.mat = σ.mat) : PPTApprox σ ε := by
  obtain ⟨τ,g,k⟩ := h
  exact ⟨τ,g,by rwa [←e]⟩

theorem PPTApprox.mono (h : PPTApprox ρ ε) (e : ε ≤ δ) : PPTApprox ρ δ := by
  obtain ⟨τ,g,k⟩ := h
  exact ⟨τ,g,fun M m => (k M m).trans e⟩

theorem PPTApprox.near (h : PPTApprox ρ ε) (e : dist₁ σ ρ ≤ δ) : PPTApprox σ (δ+ε) := by
  obtain ⟨τ,g,k⟩ := h
  refine ⟨τ,g,fun M m => ?_⟩
  have b := k M m
  change evaluation _ (_ - _) ≤ _ at b ⊢
  rw [map_sub,eval_mean,eval_mean] at b ⊢
  linarith only [b,(dist₁.mean _ _ m.2.1).trans e]

theorem SignedTests.near (h : SignedTests ρ ε) (e : dist₁ σ ρ ≤ δ) : SignedTests σ (δ+ε) := by
  intro M m
  linarith only [h M m,(dist₁.mean _ _ m.2).trans e]

theorem SignedTests.mono (h : SignedTests ρ ε) (e : ε ≤ δ) : SignedTests ρ δ :=
  fun M m => (h M m).trans (add_le_add le_rfl e)

theorem crop_relabel (ρ : State (A × B)) (e : C ≃ A) (f : D ≃ B) :
    (crop ρ ((Equiv.prodUnique C Unit).trans e) ((Equiv.prodUnique D Unit).trans f)).mat =
      (ρ.relabel (e.prodCongr f)).mat := by
  ext x y : 1
  rw [crop_entry,State.relabel_mat,Fintype.sum_unique,Fintype.sum_unique]
  rfl

theorem PPTApprox.relabel (h : PPTApprox ρ ε) (e : C ≃ A) (f : D ≃ B) :
    PPTApprox (ρ.relabel (e.prodCongr f)) ε :=
  (h.crop _ _).congr (crop_relabel _ e f)

theorem Approx.relabel (h : Approx ρ ε) (e : C ≃ A) (f : D ≃ B) :
    Approx (ρ.relabel (e.prodCongr f)) ε :=
  (h.crop _ _).congr (crop_relabel _ e f)

theorem PPTApprox.flip (h : PPTApprox ρ ε) : PPTApprox (flipState ρ) ε := by
  obtain ⟨τ,g,k⟩ := h
  refine ⟨flipState τ,?_,?_⟩
  · rw [flipState,State.relabel_mat];exact swap_sep g
  intro M m
  let e := Equiv.prodComm A B
  have a : Admissible (renameOp e M) := by
    refine ⟨embed_hermitian _ m.1,(embed_norm _ _).trans m.2.1,?_⟩
    have p : pt (renameOp e M) = renameOp e (ptRight M) := rfl
    rw [p,pt_eq]
    exact (embed_norm _ _).trans ((op_transpose _).le.trans m.2.2)
  have eq (σ : State (A × B)) : (flipState σ).mean M = σ.mean (renameOp e M) := by
    have v := σ.relabel_mean e.symm (renameOp e M)
    have q : (renameOp e M).submatrix e.symm e.symm = M := by ext;simp [renameOp,e]
    rw [q] at v
    exact v
  have b := k _ a
  change evaluation _ (_ - _) ≤ _ at b ⊢
  rw [map_sub,eval_mean,eval_mean,eq,eq]
  rwa [map_sub,eval_mean,eval_mean] at b

end ThermalSeparability
