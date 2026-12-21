import JointAreaLaws.Cells.Place

/-! Tensor products inside one region decomposed as a disjoint union. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {D d : ℕ} {Λ : Box D d} {X : Type} [Fintype X] [DecidableEq X]
  {A B : Λ.Region} (e : X ≃ Λ.Config)

def halves (h : Disjoint A B) : Λ.Basis (A ∪ B) ≃ Λ.Basis A × Λ.Basis B where
  toFun x := (fun i => x ⟨_,mem_union_left _ i.property⟩,fun i => x ⟨_,mem_union_right _ i.property⟩)
  invFun x i := if hi : i.val ∈ A then x.1 ⟨_,hi⟩ else
    x.2 ⟨_,(mem_union.mp i.property).resolve_left hi⟩
  left_inv x := by
    funext i
    by_cases hi : i.val ∈ A <;> simp [hi]
  right_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [i.property]
    have hn := disjoint_right.mp h i.property
    simp [hn]

def couple (h : Disjoint A B) : Op (Λ.Basis A × Λ.Basis B) →⋆ₐ[ℂ] Op X :=
  (here e (A ∪ B)).comp (renameOp (halves h))

theorem couple_norm (h : Disjoint A B) (L : Op (Λ.Basis A × Λ.Basis B)) :
    ‖couple e h L‖ = ‖L‖ := (here_norm _ _ _).trans (ren_norm _ _)

abbrev portion (S : Λ.Region) (x : X) := ((Λ.split S).symm (e x)).1

theorem here_entry (S : Λ.Region) (L : Op (Λ.Basis S)) (x y : X) :
    here e S L x y = L (portion e S x) (portion e S y) *
      if (∀ i,i ∉ S → e x i = e y i) then 1 else 0 :=
  Λ.lift_apply _ _ _

theorem couple_entry (h : Disjoint A B) (L : Op (Λ.Basis A × Λ.Basis B)) (x y : X) :
    couple e h L x y =
      L (portion e A x,portion e B x) (portion e A y,portion e B y) *
      if (∀ i,i ∉ A ∪ B → e x i = e y i) then 1 else 0 :=
  here_entry e (A ∪ B) (renameOp (halves h) L) x y

omit [Fintype X] [DecidableEq X] in
theorem unite (h : Disjoint A B) (x y : X) :
    (∀ i,i ∉ A → e x i = e y i) ↔ portion e B x = portion e B y ∧
      (∀ i,i ∉ A ∪ B → e x i = e y i) := by
  constructor
  · intro k
    exact ⟨funext fun i => k i.val (disjoint_right.mp h i.property),
      fun i hi => k i fun h' => hi (mem_union_left _ h')⟩
  rintro ⟨k,l⟩ i hi
  by_cases hb : i ∈ B
  · exact congrFun k ⟨i,hb⟩
  exact l i (by simp [hi,hb])

theorem couple_left (h : Disjoint A B) (M : Op (Λ.Basis A)) :
    couple e h (leftOp _ _ M) = here e A M := by
  ext x y
  rw [couple_entry,here_entry,left_eq,kroneckerMap_apply,one_apply]
  simp only [unite e h,ite_and]
  split_ifs <;> simp

theorem couple_right (h : Disjoint A B) (M : Op (Λ.Basis B)) :
    couple e h (rightOp _ _ M) = here e B M := by
  ext x y
  rw [couple_entry,here_entry,right_eq,kroneckerMap_apply,one_apply]
  simp only [unite e h.symm,union_comm B A,ite_and]
  split_ifs <;> simp

theorem couple_onto {M : Op X} (h : Disjoint A B) (ha : Acts e (A ∪ B) M)
    (hm : M.IsHermitian) :
    ∃ L : Op (Λ.Basis A × Λ.Basis B),couple e h L = M ∧ L.IsHermitian := by
  obtain ⟨L,rfl⟩ := (acts_iff e).mp ha
  have hl : L.IsHermitian := by
    have hk : here e (A ∪ B) (Lᴴ-L) = 0 := by rw [map_sub,embed_star,hm.eq,sub_self]
    have he := here_norm e (A ∪ B) (Lᴴ-L)
    rw [hk,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at he
    exact he
  refine ⟨renameOp (halves h).symm L,?_,embed_hermitian _ hl⟩
  exact congrArg (here e _) (ren_inv _ _)

end JointAreaLaws.Cells
