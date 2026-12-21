import JointAreaLaws.Core.Intertwine
import JointAreaLaws.Decode.Product
import JointAreaLaws.Wire.Vectors
import Mathlib.GroupTheory.Perm.Sign

/-! Attach an alternating set of tags to transfer the signed estimates
to the unsigned interchange process. -/
noncomputable section
namespace JointAreaLaws.Core
open Matrix Equiv Gibbs Lower Real Finset
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

open Classical in
def character (d : I → I) : ℂ :=
  if h : Function.Bijective d then ((Perm.sign (Equiv.ofBijective d h) : ℤ) : ℂ) else 0

theorem char_perm (p : Perm I) : character p = ((Perm.sign p:ℤ):ℂ) := by
  rw [character,dif_pos p.bijective,show Equiv.ofBijective (⇑p) p.bijective = p by ext;rfl]

theorem char_id : character (id : I → I) = 1 := by
  rw [show (id : I → I) = (⇑(1:Perm I)) from rfl,char_perm];simp

theorem char_norm (p : Perm I) : ‖character p‖ = 1 := by
  rw [char_perm]
  rcases Int.units_eq_one_or (Perm.sign p) with h|h <;> simp [h]

theorem char_swap {i j : I} (h : i ≠ j) (d : I → I) :
    character (d ∘ swap i j) = - character d := by
  by_cases hd : Function.Bijective d
  · let p := Equiv.ofBijective d hd
    change character (⇑(p * swap i j)) = -character (⇑p)
    rw [char_perm,char_perm,Perm.sign_mul,Perm.sign_swap h];simp
  have h' := mt (Function.Bijective.of_comp_iff d (swap i j).bijective).mp hd
  rw [character,dif_neg h',character,dif_neg hd,neg_zero]

def size (I : Type) [Fintype I] [DecidableEq I] := √(mass (character (I := I)))
theorem char_ne : (character (I := I)) ≠ 0 := fun h => by
  have ht := congrFun h id;rw [char_id,Pi.zero_apply] at ht;exact one_ne_zero ht
theorem size_pos (I : Type) [Fintype I] [DecidableEq I] : 0 < size I :=
  sqrt_pos.mpr (mass_pos char_ne)
def parity (d : I → I) : ℂ := (size I:ℂ)⁻¹ * character d

theorem parity_norm (p : Perm I) : ‖parity p‖ = (size I)⁻¹ := by
  rw [parity,norm_mul,norm_inv,char_norm,Complex.norm_real,Real.norm_of_nonneg (size_pos I).le,mul_one]

theorem parity_mass : ∑ d : I → I, star (parity d)*parity d = 1 := Wire.normalize char_ne

def tag : Matrix (I → C × I) (I → C) ℂ :=
  Matrix.of fun y x => if Prod.fst ∘ y = x then parity (Prod.snd ∘ y) else 0

def zip (x : I → C) (d : I → I) (i : I) := (x i,d i)

omit [Fintype C] in
theorem tag_entry (y : I → C × I) (x : I → C) :
    tag y x = if Prod.fst ∘ y = x then parity (Prod.snd ∘ y) else 0 := rfl

theorem tag_iso : (tag (I := I) (C := C))ᴴ * tag (I := I) (C := C) = 1 := by
  ext x y
  rw [Matrix.mul_apply,← (Decode.together I C I).sum_comp,Fintype.sum_prod_type]
  have he (a : I → C) (b : I → I) (z) :
      tag (Decode.together I C I (a,b)) z = if a = z then parity b else 0 := rfl
  simp only [conjTranspose_apply,he,apply_ite (star : ℂ → ℂ),star_zero,ite_mul,
    zero_mul,← ite_sum_zero,sum_ite_eq',mem_univ,if_true,Matrix.one_apply]
  by_cases h : x = y <;> simp [h]
  exact parity_mass

theorem tag_apply (v : (I → C) → ℂ) (y : I → C × I) :
    (tag *ᵥ v) y = parity (Prod.snd ∘ y) * v (Prod.fst ∘ y) := by
  simp [mulVec,dotProduct,tag_entry,ite_mul]

def unsigned (C : Type) [DecidableEq C] (i j : I) := (1 : Op (I → C)) - onSlots C (swap i j)

omit [Fintype C] in
theorem unsigned_star (i j : I) : (unsigned C i j)ᴴ = unsigned C i j := by
  simp [unsigned]

theorem tag_bond (i j : I) : bond (C × I) i j * tag = tag * unsigned C i j := by
  apply Matrix.mulVec_injective
  funext v y
  rw [← mulVec_mulVec,← mulVec_mulVec,tag_apply _ y,unsigned,sub_mulVec,one_mulVec,
    Pi.sub_apply,onSlots_apply]
  by_cases h : i = j
  · subst j;simp [bond_self]
  rw [bond,signed,if_neg h,sub_neg_eq_add,add_mulVec,one_mulVec,Pi.add_apply,onSlots_apply,tag_apply,tag_apply]
  change parity (Prod.snd ∘ y) * v (Prod.fst ∘ y) +
    parity ((Prod.snd ∘ y) ∘ swap i j) * v ((Prod.fst ∘ y) ∘ swap i j) = _
  rw [parity,parity,char_swap h]
  ring

end JointAreaLaws.Core
