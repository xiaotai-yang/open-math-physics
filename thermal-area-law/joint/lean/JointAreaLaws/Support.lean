import JointAreaLaws.Model

/-! Support is exact identity extension. These identities are valid for
site-dependent local dimensions and allow either side to be empty. -/
noncomputable section
namespace JointAreaLaws.Box
open Gibbs Matrix Finset
open scoped Kronecker
variable {D d : ℕ} (Λ : Box D d) {A Z : Λ.Region}

theorem split_in (a : Λ.Basis A) (b : Λ.Basis Aᶜ) (x : Λ.Point) (h : x ∈ A) :
    Λ.split A (a,b) x = a ⟨x,h⟩ := dif_pos h

theorem split_out (a : Λ.Basis A) (b : Λ.Basis Aᶜ) (x : Λ.Point) (h : x ∉ A) :
    Λ.split A (a,b) x = b ⟨x,mem_compl.mpr h⟩ := dif_neg h

theorem lift_apply (L : Op (Λ.Basis Z)) (x y : Λ.Config) :
    Λ.lift Z L x y =
    L ((Λ.split Z).symm x).1 ((Λ.split Z).symm y).1 *
      (if (∀ i, i ∉ Z → x i = y i) then 1 else 0) := by
  classical
  have e : ((Λ.split Z).symm x).2 = ((Λ.split Z).symm y).2 ↔
       ∀ i, i ∉ Z → x i = y i := by
    constructor
    · intro h i hi
      exact congrFun h ⟨i,mem_compl.mpr hi⟩
    · intro h
      funext i
      exact h i.val (mem_compl.mp i.property)
  simp [lift, kroneckerMap_apply, Matrix.one_apply, e]

theorem across_left {X : Op Λ.Config} (h : Λ.Supported Z X) (hz : Z ⊆ A) :
    ∃ L : Op (Λ.Basis A), Λ.across A X = L ⊗ₖ (1 : Op (Λ.Basis Aᶜ)) := by
  classical
  obtain ⟨P,rfl⟩ := h
  let w : Λ.Basis Aᶜ := fun _ => 0
  let f := fun a : Λ.Basis A => Λ.split A (a,w)
  refine ⟨(Λ.lift Z P).submatrix f f,?_⟩
  ext ⟨a,b⟩ ⟨a',b'⟩
  change Λ.lift Z P (Λ.split A (a,b)) (Λ.split A (a',b')) =
    Λ.lift Z P (f a) (f a') * (1 : Op (Λ.Basis Aᶜ)) b b'
  rw [Matrix.one_apply, lift_apply]
  by_cases e : b = b'
  · subst b'
    rw [if_pos rfl, mul_one, lift_apply]
    have hv (u : Λ.Basis A) : ((Λ.split Z).symm (Λ.split A (u,b))).1 =
        ((Λ.split Z).symm (f u)).1 := by
      funext i
      change Λ.split A (u,b) i.val = Λ.split A (u,w) i.val
      rw [split_in _ _ _ _ (hz i.property), split_in _ _ _ _ (hz i.property)]
    have hd : (∀ i, i ∉ Z → Λ.split A (a,b) i = Λ.split A (a',b) i) ↔
        (∀ i, i ∉ Z → f a i = f a' i) := by
      unfold f
      constructor <;> intro hh i hi <;> by_cases k : i ∈ A
      · simpa only [Λ.split_in _ _ _ k] using hh i hi
      · rw [Λ.split_out _ _ _ k, Λ.split_out _ _ _ k]
      · simpa only [Λ.split_in _ _ _ k] using hh i hi
      · rw [Λ.split_out _ _ _ k, Λ.split_out _ _ _ k]
    rw [hv, hv, if_congr hd rfl rfl]
  · have hn : ¬ (∀ i, i ∉ Z → Λ.split A (a,b) i = Λ.split A (a',b') i) := by
      intro hh
      apply e
      funext i
      have k := mem_compl.mp i.property
      simpa only [Λ.split_out _ _ _ k] using hh i.val (fun h => k (hz h))
    rw [if_neg hn, if_neg e, mul_zero, mul_zero]

/-- Flipping the cut exchanges the two factors. -/
def doubleCompl (A : Λ.Region) : Λ.Basis A ≃ Λ.Basis Aᶜᶜ where
  toFun a i := a ⟨i.val,by simpa using i.property⟩
  invFun a i := a ⟨i.val,by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem doubleCompl_apply (A : Λ.Region) (a : Λ.Basis A) (i : ↥(Aᶜᶜ : Λ.Region)) :
    Λ.doubleCompl A a i = a ⟨i.val,by simpa using i.property⟩ := rfl

theorem split_swap (a : Λ.Basis A) (b : Λ.Basis Aᶜ) :
    Λ.split A (a,b) = Λ.split Aᶜ (b,Λ.doubleCompl A a) := by
  funext i
  by_cases hi : i ∈ A
  · rw [Λ.split_in _ _ _ hi, Λ.split_out _ _ _ (by simpa using hi), doubleCompl_apply]
  · rw [Λ.split_out _ _ _ hi, Λ.split_in _ _ _ (mem_compl.mpr hi)]

theorem across_right {X : Op Λ.Config} (h : Λ.Supported Z X) (hz : Z ⊆ Aᶜ) :
    ∃ L : Op (Λ.Basis Aᶜ), Λ.across A X = (1 : Op (Λ.Basis A)) ⊗ₖ L := by
  obtain ⟨L,he⟩ := Λ.across_left h hz
  refine ⟨L,?_⟩
  ext ⟨a,b⟩ ⟨a',b'⟩
  change X (Λ.split A (a,b)) (Λ.split A (a',b')) = (1 : Op (Λ.Basis A)) a a' * L b b'
  rw [Λ.split_swap, Λ.split_swap a' b']
  change Λ.across Aᶜ X (b,Λ.doubleCompl A a) (b',Λ.doubleCompl A a') = _
  rw [he]
  simp [kroneckerMap_apply, Matrix.one_apply, mul_comm]

theorem right_complement (ρ : State Λ.Config) (A : Λ.Region) :
    (right (Λ.onCut A ρ)).mat = (left (Λ.onCut Aᶜ ρ)).mat := by
  rw [right_mat, left_mat, onCut, onCut, State.relabel_mat, State.relabel_mat]
  ext b b'
  unfold CkgGap.matPtrace1 CkgGap.matPtrace2
  rw [← Equiv.sum_comp (Λ.doubleCompl A)]
  exact sum_congr rfl fun a _ => by
    simp only [submatrix_apply, Λ.split_swap a b, Λ.split_swap a b']

theorem mi_eq (ρ : State Λ.Config) (A : Λ.Region) :
    Λ.mi ρ A = Λ.regionEntropy ρ A + Λ.regionEntropy ρ Aᶜ - S ρ := by
  rw [mi, mutualInfo, S_congr (Λ.right_complement ρ A), onCut, S_relabel]
  rfl

end JointAreaLaws.Box
