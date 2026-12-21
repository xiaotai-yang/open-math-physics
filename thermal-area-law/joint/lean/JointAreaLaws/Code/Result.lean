import JointAreaLaws.Code.Deliver

/-! A branch can choose a dependent output, including a different tensor width. The cost index and the specified binary string are checked on both branches. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I J : Type} {T : Tape I} {b : I → Bool}

theorem Reads.branch (h : Reads T b) (F : I → Word)
    (ht : Pass (fun i : {i // b i = true} => T.r i.val) (fun i => T.n i.val)
      (fun i => T.data i.val) (fun i => F i.val))
    (hf : Pass (fun i : {i // b i ≠ true} => T.r i.val) (fun i => T.n i.val)
      (fun i => T.data i.val) (fun i => F i.val)) :
    Pass T.r T.n T.data F := by
  obtain ⟨P,t,⟨p,hp⟩,ht⟩ := ht
  obtain ⟨Q,u,⟨q,hq⟩,hf⟩ := hf
  have hh := Pass.pair h (Pass.refl T.r T.n T.data) T.scan T.room (scanner b)
  have hn : Linear T.r T.n (fun i => (T.n i+1)*(T.r i+2)^(p+q)) :=
    ⟨p+q,fun _ => le_rfl⟩
  refine Pass.trans hh ⟨Script.branch peek (pop ;;ₛ P) (pop ;;ₛ Q),_,
    ((Linear.small (Small.const _ 1)).add hn).add_right 1,?_⟩
  intro i
  change Prefix _ (b i :: T.data i) _ _
  by_cases he : b i = true
  · rw [he]
    exact ((ht ⟨i,he⟩).whenTrue Q).mono (Nat.succ_le_succ (Nat.add_le_add_left
      ((hp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) _))
  rw [Bool.eq_false_iff.mpr he]
  exact ((hf ⟨i,he⟩).whenFalse P).mono (Nat.succ_le_succ (Nat.add_le_add_left
    ((hq _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) _))

structure Request (I : Type) where
  result : I → Type
  encode : ∀ i,result i → Word
  price : ∀ i,result i → ℕ
  valid : ∀ i,result i → Prop

namespace Request
variable (R : Request I)
def pull (f : J → I) : Request J :=
  ⟨fun j => R.result (f j),fun j => R.encode (f j),fun j => R.price (f j),fun j => R.valid (f j)⟩

def run (T : Tape I) :=
  ∃ y : ∀ i,R.result i,Pass T.r T.n T.data (fun i => R.encode i (y i)) ∧
    Small T.r (fun i => R.price i (y i)) ∧ ∀ i,R.valid i (y i)

theorem both (h : Reads T b)
    (ht : (R.pull (@Subtype.val I (fun i => b i = true))).run (T.pull Subtype.val))
    (hf : (R.pull (@Subtype.val I (fun i => b i ≠ true))).run (T.pull Subtype.val)) :
    R.run T := by
  obtain ⟨Y,ht,hs,he⟩ := ht
  obtain ⟨Z,hf,hr,hv⟩ := hf
  let out (i : I) : R.result i := if e : b i = true then Y ⟨i,e⟩ else Z ⟨i,e⟩
  refine ⟨out,h.branch _ ?_ ?_,Small.of_parts (p := fun i => b i = true) ?_ ?_,?_⟩
  · exact ht.congr (fun _ => rfl) (fun i => by unfold out;rw [dif_pos i.property];rfl)
  · exact hf.congr (fun _ => rfl) (fun i => by unfold out;rw [dif_neg i.property];rfl)
  · exact hs.mono fun i => by unfold out;rw [dif_pos i.property];exact le_rfl
  · exact hr.mono fun i => by unfold out;rw [dif_neg i.property];exact le_rfl
  intro i;unfold out;split
  · rename_i hu;exact he ⟨i,hu⟩
  rename_i hu;exact hv ⟨i,hu⟩
end Request


end JointAreaLaws.Code
