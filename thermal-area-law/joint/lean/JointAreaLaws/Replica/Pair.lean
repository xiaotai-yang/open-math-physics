import JointAreaLaws.Replica.Collision
import JointAreaLaws.Cells.Expansion

/-! Extract any two replicas as the first two factors. A permutation of right-hand coordinates changes a test on one replica only through the image of that replica. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {i j : I}

abbrev except (i j : I) := {t : I // t ≠ i ∧ t ≠ j}

def pick (X : Type) (h : j ≠ i) : (I → X) ≃ (X × X) × (except i j → X) where
  toFun x := ((x i,x j),fun a => x a.val)
  invFun a t := if g : t = i then a.1.1 else if f : t = j then a.1.2 else a.2 ⟨t,g,f⟩
  left_inv x := by funext t;dsimp only;split_ifs <;> subst_vars <;> rfl
  right_inv x := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun a => ?_)
    · simp
    · simp [h]
    simp [a.property.1,a.property.2]

abbrev both (X : Type) [Fintype X] [DecidableEq X] (h : j ≠ i) := onFactor (pick X h)

theorem both_entry (h : j ≠ i) (M : Op (X × X)) (x y : I → X) :
    both X h M x y =
      if ∀ a,a ≠ i → a ≠ j → x a = y a then M (x i,x j) (y i,y j) else 0 := by
  have he : (pick X h x).2 = (pick X h y).2 ↔ ∀ a,a ≠ i → a ≠ j → x a = y a :=
    ⟨fun g a ha hb => congrFun g ⟨a,ha,hb⟩,fun g => funext fun a => g _ a.property.1 a.property.2⟩
  simp only [both,onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply,he,mul_ite,mul_one,mul_zero]
  rfl

theorem picked_left (h : j ≠ i) (M : Op X) : both X h (leftOp _ _ M) = oneFactor i M := by
  ext x y
  have he : (∀ a,a ≠ i → x a = y a) ↔
    (∀ a,a ≠ i → a ≠ j → x a = y a) ∧ x j = y j := by
    refine ⟨fun g => ⟨fun a hi _ => g _ hi,g _ h⟩,?_⟩
    rintro ⟨g,k⟩ a hi;by_cases hj : a = j
    · subst a;exact k
    exact g a hi hj
  simp only [both_entry,Decode.factor_entry,he,Cells.left_eq,kroneckerMap_apply,one_apply,ite_and,
    mul_ite,mul_one,mul_zero]

theorem picked_right (h : j ≠ i) (M : Op X) : both X h (Cells.rightOp _ _ M) = oneFactor j M := by
  ext x y
  have he : (∀ a,a ≠ j → x a = y a) ↔
    (∀ a,a ≠ i → a ≠ j → x a = y a) ∧ x i = y i := by
    refine ⟨fun g => ⟨fun a _ hj => g _ hj,g _ h.symm⟩,?_⟩
    rintro ⟨g,k⟩ a hj;by_cases hi : a = i
    · subst a;exact k
    exact g a hi hj
  simp only [both_entry,Decode.factor_entry,he,Cells.right_eq,kroneckerMap_apply,one_apply,ite_and,
    ite_mul,one_mul,zero_mul]

variable {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  (M : Op (Space X Y W))

def sw (X Y : Type) (W : Fin k → Type) : Perm (Space X Y W × Space X Y W) where
  toFun x := ((((x.1.1.1,x.2.1.2),x.1.2)),((x.2.1.1,x.1.1.2),x.2.2))
  invFun x := ((((x.1.1.1,x.2.1.2),x.1.2)),((x.2.1.1,x.1.1.2),x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] in
theorem right_eq (σ : Perm I) (i : I) (x y : I → Y) :
    (∀ t,t ≠ i → x (σ t) = y (σ t)) ↔ (∀ t,t ≠ σ i → x t = y t) := by
  constructor
  · intro h t ht;obtain ⟨a,rfl⟩ := σ.surjective t
    exact h _ (fun g => ht (congrArg _ g))
  exact fun h t ht => h _ (fun g => ht (σ.injective g))

theorem twist_entry (σ : Perm I) (i : I) (x y : I → Space X Y W) :
    renameOp (twist X Y W σ) (oneFactor i M) x y =
      if (∀ t,t ≠ i → (x t).1.1 = (y t).1.1 ∧ (x t).2 = (y t).2) ∧
        (∀ t,t ≠ σ i → (x t).1.2 = (y t).1.2)
      then M (((x i).1.1,(x (σ i)).1.2),(x i).2) (((y i).1.1,(y (σ i)).1.2),(y i).2) else 0 := by
  change oneFactor i M (swivel X Y W σ x) (swivel X Y W σ y) = _
  have he (t) : swivel X Y W σ x t = swivel X Y W σ y t ↔
    ((x t).1.1 = (y t).1.1 ∧ (x t).2 = (y t).2) ∧ (x (σ t)).1.2 = (y (σ t)).1.2 := by
    simp only [swivel,Prod.mk.injEq];tauto
  simp only [Decode.factor_entry,he,forall_and,
    right_eq σ i (fun t => (x t).1.2) (fun t => (y t).1.2)]
  rfl


end JointAreaLaws.Replica
