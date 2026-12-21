import JointAreaLaws.Plane.Dilute

/-! Conditional mutual information of a boundary bit, as the drop in
relative entropy to a state which forgets just that bit. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs Matrix Real CkgGap Finset
open scoped MatrixOrder ComplexOrder Kronecker
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def orient (ρ : State ((A × B) × C)) : State (A × B × C) :=
  ρ.relabel (Equiv.prodAssoc A B C).symm

def conditional (ρ : State ((A × B) × C)) :=
  S (left ρ) + S (right (orient ρ)) - S (right (left ρ)) - S ρ

theorem product_log {σ : State A} {τ : State B} (hs : σ.Faithful) (ht : τ.Faithful) :
    (σ.prod τ).eval log = σ.eval log ⊗ₖ (1 : Op B) + (1 : Op A) ⊗ₖ τ.eval log := by
  have he : (σ.prod τ).mat = matKron σ.mat τ.mat := State.prod_mat _ _
  rw [spectral_eval,hermFn_congr _ (matKron_posDef (pd_state hs) (pd_state ht)).1 he log,
    matKron_hermFn_log (pd_state hs) (pd_state ht),spectral_eval,spectral_eval]
  rfl

theorem relative_product {ρ : State (A × B)} {σ : State A} (hs : σ.Faithful)
    (ht : (right ρ).Faithful) :
    ρ.entropy (σ.prod (right ρ)) = S (right ρ) - S ρ - ((left ρ).mean (σ.eval log)).re := by
  rw [State.entropy,State.mean_diff,Complex.sub_re,ρ.log_self,product_log hs ht,
    State.mean_add,Complex.add_re,← left_mean,← right_mean,State.log_self]
  unfold S;ring

theorem orient_left (ρ : State ((A × B) × C)) : (left (orient ρ)).mat = (left (left ρ)).mat := by
  simp only [orient,left_mat,State.relabel_mat]
  ext i j
  rw [matPtrace2,matPtrace2,Fintype.sum_prod_type]
  rfl

theorem product_left (σ : State A) (ρ : State ((A × B) × C)) :
    (left (((σ.prod (right (orient ρ))).relabel (Equiv.prodAssoc A B C)))).mat =
      (σ.prod (right (left ρ))).mat := by
  simp only [left_mat,orient,State.relabel_mat,State.prod_mat,right_mat]
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [matPtrace1,matPtrace2,submatrix_apply,kroneckerMap_apply,
    Equiv.prodAssoc_apply,Equiv.prodAssoc_symm_apply,← mul_sum]
  rw [sum_comm]

def fair : State Bool where
  U := 1
  unit := one_mem _
  p _ := 1/2
  pos _ := by norm_num
  sum := by norm_num

theorem fair_faithful : fair.Faithful := by intro i;change (0:ℝ) < 1/2;norm_num
theorem fair_mat (a b : Bool) : fair.mat a b = if a = b then (1/2:ℂ) else 0 := by
  by_cases h : a = b <;> simp [State.mat,State.eval,fair,h]

abbrev forgetBit (ρ : State ((Bool × B) × C)) :=
  (fair.prod (right (orient ρ))).relabel (Equiv.prodAssoc Bool B C)

theorem blank_entry (ρ : State ((Bool × B) × C)) (a a' : Bool) (b b' : B) (c c' : C) :
    (forgetBit ρ).mat ((a,b),c) ((a',b'),c') =
      if a = a' then (ρ.mat ((false,b),c) ((false,b'),c') + ρ.mat ((true,b),c) ((true,b'),c'))/2
      else 0 := by
  rw [State.relabel_mat,State.prod_mat,right_mat,orient,State.relabel_mat]
  simp only [submatrix_apply,kroneckerMap_apply,Equiv.prodAssoc_apply,matPtrace1,
    Fintype.sum_bool,Equiv.prodAssoc_symm_apply,fair_mat]
  split <;> ring

theorem orient_faithful {ρ : State ((A × B) × C)} (hp : ρ.Faithful) : (orient ρ).Faithful :=
  fun _ => hp _

theorem blank_faithful {ρ : State ((Bool × B) × C)} (hp : ρ.Faithful) :
    (forgetBit ρ).Faithful :=
  fun _ => (State.prod_faithful _ _ fair_faithful (faithful_right (orient_faithful hp))) _

theorem conditional_eq [Nonempty C] {ρ : State ((Bool × B) × C)} (hp : ρ.Faithful) :
    conditional ρ = ρ.entropy (forgetBit ρ) - (left ρ).entropy (left (forgetBit ρ)) := by
  have he : ρ.entropy (forgetBit ρ) = (orient ρ).entropy (fair.prod (right (orient ρ))) := by
    rw [← State.relabel_entropy _ _ (Equiv.prodAssoc Bool B C)]
    rw [show (orient ρ).relabel (Equiv.prodAssoc Bool B C) = ρ from
      ρ.relabel_cancel (Equiv.prodAssoc Bool B C).symm]
  rw [he,State.entropy_congr (ρ := left ρ) (σ := left ρ) rfl (product_left fair ρ),
    relative_product fair_faithful (faithful_right (orient_faithful hp)),
    relative_product fair_faithful (faithful_right (faithful_left hp))]
  have h : (left (orient ρ)).mean (fair.eval log) = (left (left ρ)).mean (fair.eval log) := by
    rw [State.mean,State.mean,orient_left]
  have ho : S (orient ρ) = S ρ := S_relabel _ _
  rw [conditional,h,ho];ring

end JointAreaLaws.Plane
