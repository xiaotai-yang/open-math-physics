import JointAreaLaws.Links.Cost

/-! A finite family of auxiliary paths with possibly different lengths.
A new path is split off as the last tensor factor. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Finset Equiv
open scoped Kronecker

variable {I X : Type} [DecidableEq I] {i j : I} {s : Finset I}

abbrev Parts (P : I → Type) (s : Finset I) := (a : ↥s) → P a.val

variable (P : I → Type)

def restrict (s : Finset I) (i : I) (x : Parts P (insert i s)) : Parts P s :=
  fun a => x ⟨a.val,mem_insert_of_mem a.property⟩

def merge (hi : i ∉ s) : Parts P s × P i ≃ Parts P (insert i s) where
  toFun z a := if h : a.val = i then h.symm ▸ z.2 else
    z.1 ⟨a.val,(mem_insert.mp a.property).resolve_left h⟩
  invFun x := (restrict P s i x,x ⟨i,mem_insert_self _ _⟩)
  left_inv x := by
    refine Prod.ext (funext fun a => ?_) ?_
    · have h : a.val ≠ i := fun e => hi (e ▸ a.property)
      simp [restrict,h]
    simp
  right_inv x := by
    funext ⟨a,ha⟩
    by_cases h : a = i
    · subst a; simp
    simp [h,restrict]

theorem merge_old (hi : i ∉ s) (x) (hj : j ∈ s) :
    merge P hi x ⟨j,mem_insert_of_mem hj⟩ = x.1 ⟨j,hj⟩ := by
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  simp [merge,hn]

theorem merge_new (hi : i ∉ s) (x) :
    merge P hi x ⟨i,mem_insert_self _ _⟩ = x.2 := by simp [merge]

def peel (X : Type) (hi : i ∉ s) :
    (X × Parts P s) × P i ≃ X × Parts P (insert i s) :=
  (prodAssoc _ _ _).trans (prodCongr (Equiv.refl _) (merge P hi))

theorem peel_apply (hi : i ∉ s) (x : X) (u : Parts P s) (a : P i) :
    peel P X hi ((x,u),a) = (x,merge P hi (u,a)) := rfl

variable [∀ a,Fintype (P a)] [∀ a,DecidableEq (P a)]
  [Fintype X] [DecidableEq X]

def coordinate (hi : i ∈ s) : Op (P i) →⋆ₐ[ℂ] Op (Parts P s) :=
  onFactor (piSplitAt (⟨i,hi⟩ : ↥s) fun a => P a.val)

theorem coord_entry (hi : i ∈ s) (M : Op (P i)) (x y : Parts P s) :
    coordinate P hi M x y = if ∀ a : ↥s, a.val ≠ i → x a = y a then
      M (x ⟨i,hi⟩) (y ⟨i,hi⟩) else 0 := by
  let e := piSplitAt (⟨i,hi⟩ : ↥s) fun a => P a.val
  have he : (e x).2 = (e y).2 ↔ ∀ a : ↥s, a.val ≠ i → x a = y a :=
    ⟨fun h a ha => congrFun h ⟨a,fun k => ha (congrArg Subtype.val k)⟩,
     fun h => funext fun a => h a.val (fun k => a.property (Subtype.ext k))⟩
  change onFactor e M x y = _
  rw [onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply]
  simp only [he,mul_ite,mul_one,mul_zero]
  rfl

theorem coord_old (hi : i ∉ s) (hj : j ∈ s) (M : Op (P j)) :
    renameOp (merge P hi) (coordinate P (mem_insert_of_mem hj) M) =
      coordinate P hj M ⊗ₖ (1:Op (P i)) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  have he : (∀ u : ↥(insert i s), u.val ≠ j →
      merge P hi (x,a) u = merge P hi (y,b) u) ↔
      (∀ u : ↥s,u.val ≠ j → x u = y u) ∧ a = b := by
    constructor
    · intro h
      refine ⟨fun u hu => ?_,?_⟩
      · simpa only [merge_old P hi _ u.property] using h ⟨_,mem_insert_of_mem u.property⟩ hu
      have hij : i ≠ j := fun e => hi (e ▸ hj)
      simpa only [merge_new] using h ⟨_,mem_insert_self _ _⟩ hij
    rintro ⟨hx,rfl⟩ ⟨u,hu⟩ huv
    rcases mem_insert.mp hu with rfl|h
    · rw [merge_new,merge_new]
    rw [merge_old P hi _ h,merge_old P hi _ h]
    exact hx _ huv
  change coordinate P _ M _ _ = (coordinate P hj M ⊗ₖ (1:Op (P i))) (x,a) (y,b)
  simp only [coord_entry,he,merge_old P hi _ hj,kroneckerMap_apply,one_apply]
  simp only [ite_and,mul_ite,mul_one,mul_zero]
  split_ifs <;> rfl

theorem coord_new (hi : i ∉ s) (M : Op (P i)) :
    renameOp (merge P hi) (coordinate P (mem_insert_self i s) M) =
      (1:Op (Parts P s)) ⊗ₖ M := by
  ext ⟨x,a⟩ ⟨y,b⟩
  have he : (∀ u : ↥(insert i s), u.val ≠ i →
      merge P hi (x,a) u = merge P hi (y,b) u) ↔ x = y := by
    constructor
    · intro h
      funext u
      have hu : u.val ≠ i := fun e => hi (e ▸ u.property)
      simpa only [merge_old P hi _ u.property] using h ⟨_,mem_insert_of_mem u.property⟩ hu
    rintro rfl ⟨u,hu⟩ huv
    have h := (mem_insert.mp hu).resolve_left huv
    rw [merge_old P hi _ h,merge_old P hi _ h]
  change coordinate P _ M _ _ = ((1:Op (Parts P s)) ⊗ₖ M) (x,a) (y,b)
  simp only [coord_entry,he,merge_new,kroneckerMap_apply,one_apply,ite_mul,one_mul,zero_mul]

theorem peel_old (hi : i ∉ s) (hj : j ∈ s) (A : Op X) (M : Op (P j)) :
    renameOp (peel P X hi) (A ⊗ₖ coordinate P (mem_insert_of_mem hj) M) =
      (A ⊗ₖ coordinate P hj M) ⊗ₖ (1:Op (P i)) := by
  ext ⟨⟨x,u⟩,a⟩ ⟨⟨y,v⟩,b⟩
  change A x y * (renameOp (merge P hi) (coordinate P (mem_insert_of_mem hj) M) (u,a) (v,b)) =
    (A x y * coordinate P hj M u v) * (1:Op (P i)) a b
  rw [coord_old,kroneckerMap_apply,mul_assoc]

theorem peel_new (hi : i ∉ s) (A : Op X) (M : Op (P i)) :
    renameOp (peel P X hi) (A ⊗ₖ coordinate P (mem_insert_self _ _) M) =
      (A ⊗ₖ (1:Op (Parts P s))) ⊗ₖ M := by
  ext ⟨⟨x,u⟩,a⟩ ⟨⟨y,v⟩,b⟩
  change A x y * (renameOp (merge P hi) (coordinate P (mem_insert_self _ _) M) (u,a) (v,b)) =
    (A x y * (1:Op (Parts P s)) u v) * M a b
  rw [coord_new,kroneckerMap_apply,mul_assoc]

theorem peel_first (hi : i ∉ s) (A : Op X) :
    renameOp (peel P X hi) (leftOp _ _ A) =
      leftOp _ _ (leftOp X (Parts P s) A) := by
  have h := peel_new P hi A (1:Op (P i))
  rw [map_one] at h;exact h

end JointAreaLaws.Wire
