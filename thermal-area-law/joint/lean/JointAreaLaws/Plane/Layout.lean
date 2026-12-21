import JointAreaLaws.Plane.Ternary
import JointAreaLaws.Plane.Monomial
import JointAreaLaws.Algebra

/-! Bundle several computational bits at a lattice point. Empty sites
have dimension one. Agreement on a region is agreement of all the bits
whose locations belong to that region. -/
noncomputable section
namespace JointAreaLaws.Plane
open Gibbs Matrix Equiv Finset
open scoped Kronecker Matrix.Norms.L2Operator

structure Layout (I : Type) [Fintype I] (d : ℕ) where
  side : Fin 2 → ℕ
  loc : I → Site side
  space : ∀ z, 2 ^ Fintype.card {i // loc i = z} ≤ d

namespace Layout
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} (L : Layout I d)

abbrev Wires (z : Site L.side) := {i // L.loc i = z}
abbrev Word (z : Site L.side) := L.Wires z → Bool

theorem word_pos (z : Site L.side) : 0 < Fintype.card (L.Word z) := Fintype.card_pos

def box : Box 2 d where
  side := L.side
  spin z := Fintype.card (L.Word z) - 1
  bound z := by
    rw [Nat.sub_add_cancel (L.word_pos _),Fintype.card_fun,Fintype.card_bool]
    exact L.space _

def label (z : L.box.Point) : L.Word z ≃ Fin (L.box.spin z + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel (L.word_pos z)).symm

def pack : (I → Bool) ≃ L.box.Config where
  toFun w z := L.label z (fun i => w i.val)
  invFun u i := (L.label (L.loc i)).symm (u (L.loc i)) ⟨i,rfl⟩
  left_inv w := by funext i;simp
  right_inv u := by
    funext z
    apply (L.label z).symm.injective
    rw [Equiv.symm_apply_apply]
    funext i
    obtain ⟨i,hi⟩ := i
    subst z
    rfl

theorem agree (A : L.box.Region) (x y : I → Bool) :
    L.box.Agree A (L.pack x) (L.pack y) ↔ ∀ i, L.loc i ∈ A → x i = y i := by
  constructor
  · intro h i hi
    exact congrFun ((L.label (L.loc i)).injective (h _ hi)) ⟨i,rfl⟩
  · intro h z hz
    exact congrArg (L.label z) (funext fun i =>
      h (i : L.Wires z).val (by rw [i.property];exact hz))

end Layout

variable {D d : ℕ} {Λ : Box D d} {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem mono_supported (e : X ≃ Λ.Config) (p : X → X) (a : X → ℂ) (A : Λ.Region)
    (here : ∀ x y, Λ.Agree A (e x) (e y) → a x = a y ∧ Λ.Agree A (e (p x)) (e (p y)))
    (away : ∀ x, Λ.Agree Aᶜ (e (p x)) (e x)) :
    Λ.Supported A ((mono p a).submatrix e.symm e.symm) := by
  let t := (Λ.split A).trans e.symm
  let u : Λ.Basis Aᶜ := fun _ => 0
  let q (x : Λ.Basis A) := (t.symm (p (t (x,u)))).1
  let b (x : Λ.Basis A) := a (t (x,u))
  have hs (x : Λ.Basis A) (w : Λ.Basis Aᶜ) : a (t (x,w)) = b x ∧
      t.symm (p (t (x,w))) = (q x,w) := by
    have ht (v) : e (t v) = Λ.split A v := e.apply_symm_apply _
    obtain ⟨h₁,h₂⟩ := here (t (x,w)) (t (x,u)) (by rw [Box.agree_iff,ht,ht];simp)
    have ha := Box.agree_out.mp (away (t (x,w)))
    rw [ht,Equiv.symm_apply_apply] at ha
    exact ⟨h₁,Prod.ext (Box.agree_iff.mp h₂) ha⟩
  refine Box.supported_iff.mpr ⟨mono q b,?_⟩
  ext ⟨x,v⟩ ⟨y,w⟩
  change mono p a (t (x,v)) (t (y,w)) = _
  have he : p (t (x,v)) = t (y,w) ↔ q x = y ∧ v = w := by
    rw [← t.symm.injective.eq_iff,Equiv.symm_apply_apply,(hs x v).2,Prod.mk.injEq]
  simp only [mono_entry,he,(hs x v).1,kroneckerMap_apply,one_apply,ite_and,
    mul_ite,mul_one,mul_zero]
  split_ifs <;> rfl

end JointAreaLaws.Plane
