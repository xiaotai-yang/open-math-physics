import Magnets.Hull.String

/-! # The product of site units equals the embedded patch unit -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

def fill {S : Region 2} (u : Bits S) (x : Site 2) : Bool :=
  if h : x ∈ S then u ⟨x,h⟩ else false

def fit (u v : Bits S) (x y : Bits Λ) (i : Λ) : Prop :=
  if i.val ∈ S then fill u i.val = x i ∧ fill v i.val = y i else x i = y i

lemma fit_iff (l : S ⊆ Λ) (u v : Bits S) (x y : Bits Λ) :
    (∀ i, fit u v x y i) ↔ AgreeOff S x y ∧ u = selectBits l x ∧ v = selectBits l y := by
  constructor
  · intro h
    have e (i : S) : u i = selectBits l x i ∧ v i = selectBits l y i := by
      have z := h ⟨i.val,l i.property⟩
      simpa only [fit,if_pos i.property,fill,dif_pos i.property,selectBits] using z
    exact ⟨fun i w => by simpa only [fit,if_neg w] using h i,
      funext (fun i => (e i).1),funext (fun i => (e i).2)⟩
  · rintro ⟨h,rfl,rfl⟩ i
    unfold fit
    split
    next r => simp [fill,r,selectBits]
    next r => exact h _ r

lemma unit_eq (l : S ⊆ Λ) (u v : Bits S) :
    localOp l (Matrix.single u v 1) = stringOp Λ S (fill u) (fill v) := by
  classical
  ext x y : 1
  have e (i : Λ) :
      (if i.val ∈ S then Matrix.single (fill u i.val) (fill v i.val) (1:ℂ)
       else (1:Op Bool)) (x i) (y i) = if fit u v x y i then (1:ℂ) else 0 := by
    by_cases w : i.val ∈ S
    · rw [if_pos w,Matrix.single_apply,fit,if_pos w];split_ifs <;> rfl
    · rw [if_neg w,Matrix.one_apply,fit,if_neg w];split_ifs <;> rfl
  rw [localOp_entry,Matrix.single_apply,stringOp,weave_entry]
  simp only [e,Fintype.prod_ite_zero,prod_const_one,fit_iff l]
  split_ifs <;> first | rfl | tauto

theorem patch_unit (g : Signs s) (p : 0 < r) (e : r ≤ δ) (k : r ≤ 1)
    (l : S ⊆ Λ) (u v : Bits S) :
    Allows (Local s δ S) (r^S.card) (localOp l (Matrix.single u v 1)) := by
  rw [unit_eq]
  exact string_allow g p e k l _ _

end Magnets.Lee.Flow
