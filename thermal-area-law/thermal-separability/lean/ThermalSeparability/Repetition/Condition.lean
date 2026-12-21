import ThermalSeparability.Repetition.WeakTest

/-! Conditioning a pair drawn from an arbitrarily correlated product
of laboratories. The reference product on the untested systems is
just the product of the old marginals. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U V A B E F : Type}
  [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]

def Controlled (ρ : State (A × B)) (c : ℝ) : Prop :=
  ρ.mat.PosDef ∧ ∃ (α : State A) (β : State B), α.mat.PosDef ∧ β.mat.PosDef ∧
    ρ.mat ≤ (exp c:ℂ) • (α.prod β).mat

theorem Controlled.info {ρ : State (A × B)} {c : ℝ} (h : Controlled ρ c) :
    mutualInfo ρ ≤ c := by
  obtain ⟨hr,α,β,ha,hb,h⟩ := h
  exact info_cost _ α β hr ha hb h

theorem split_state_pd {ρ : State (A × B)} (h : ρ.mat.PosDef)
    (p : U × E ≃ A) (q : V × F ≃ B) : (splitState ρ p q).mat.PosDef := by
  rw [splitState,regroup,State.relabel_mat,State.relabel_mat]
  exact matReindex_posDef _ (matReindex_posDef _ h)

theorem independent_tail (α : State A) (β : State B)
    (p : U × E ≃ A) (q : V × F ≃ B) :
    (right (splitState (α.prod β) p q)).mat =
      ((right (α.relabel p)).prod (right (β.relabel q))).mat := by
  rw [right_mat,splitState,regroup,State.relabel_mat,State.relabel_mat,State.prod_mat,
    State.prod_mat,right_mat,right_mat,State.relabel_mat,State.relabel_mat]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [matPtrace1, Fintype.sum_prod_type, submatrix_apply, weave,Equiv.coe_fn_mk,
    Equiv.prodCongr_apply, Prod.map,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem control_right {ρ : State (A × B)} {c : ℝ} (h : Controlled ρ c)
    (p : U × E ≃ A) (q : V × F ≃ B) : Controlled (right (splitState ρ p q)) c := by
  obtain ⟨hr,α,β,ha,hb,h⟩ := h
  letI : Nonempty U := ((nonempty_state α).map p.symm).map Prod.fst
  letI : Nonempty V := ((nonempty_state β).map q.symm).map Prod.fst
  have hα : (α.relabel p).mat.PosDef := by rw [State.relabel_mat]; exact matReindex_posDef _ ha
  have hβ : (β.relabel q).mat.PosDef := by rw [State.relabel_mat]; exact matReindex_posDef _ hb
  refine ⟨by rw [right_mat];exact posDef_matPtrace1 (split_state_pd hr p q),
    right (α.relabel p),right (β.relabel q),by rw [right_mat];exact posDef_matPtrace1 hα,
    by rw [right_mat];exact posDef_matPtrace1 hβ,?_⟩
  have hd := posSemidef_matPtrace1 (((Matrix.le_iff.mp h).submatrix (p.prodCongr q)).submatrix
    (weave U E V F))
  rw [← independent_tail α β p q,Matrix.le_iff]
  simp only [submatrix_sub,Pi.sub_apply,submatrix_smul,Pi.smul_apply,ptr_sub,matPtrace1_smul] at hd
  simp only [right_mat,splitState,regroup,State.relabel_mat]
  exact hd

theorem next_state {ρ : State (A × B)} {c t z : ℝ} (h : Controlled ρ c)
    (p : U × E ≃ A) (q : V × F ≃ B)
    {σ : State (U × V)} {M : Op (U × V)} (ht : Weak σ M t z)
    {T : Op (A × B)} {L : Op (E × F)}
    (hs : T.submatrix (p.prodCongr q) (p.prodCongr q) = together σ.mat L) :
    ∃ ν : State (E × F), Controlled ν (c+2*t) ∧
      (ρ.mean T).re = ((left (splitState ρ p q)).mean σ.mat).re * (ν.mean L).re := by
  obtain ⟨_,α,β,ha,hb,hw⟩ := control_right h p q
  obtain ⟨ν,hν,hm,hscore⟩ := postselect (splitState ρ p q) (split_state_pd h.1 p q)
    (α.prod β) hw ht.lower ht.upper
  have he : ρ.mean T = (splitState ρ p q).mean (σ.mat ⊗ₖ L) := by
    rw [← ρ.relabel_mean (p.prodCongr q) T,hs, ← together_mean]
    rfl
  exact ⟨ν,⟨hν,α,β,ha,hb,hm⟩,by rw [he,hscore,Complex.re_ofReal_mul]⟩

theorem initial_control (α : State A) (β : State B) (ha : α.mat.PosDef) (hb : β.mat.PosDef) :
    Controlled (α.prod β) 0 :=
  ⟨by rw [State.prod_mat];exact ha.kronecker hb,α,β,ha,hb,by simp⟩

end ThermalSeparability.Repetition
