import JointAreaLaws.Code.Restore
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Uniform polynomial cost in a local budget, kept separate from the number of sites traversed. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J : Type} {r a b c : I → ℕ}

/-- The exponent is chosen once for the entire index family. -/
def Small (r a : I → ℕ) := ∃ k : ℕ,∀ i,a i ≤ (r i+2)^k

namespace Small

theorem bound (r : I → ℕ) : Small r r :=
  ⟨1,fun _ => by rw [pow_one];omega⟩

theorem const (r : I → ℕ) (k : ℕ) : Small r (fun _ => k) := by
  refine ⟨k,fun i => ?_⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

theorem mono (h : Small r b) (ha : ∀ i,a i ≤ b i) : Small r a :=
  let ⟨k,hk⟩ := h;⟨k,fun i => (ha i).trans (hk i)⟩

theorem reindex (h : Small r b) (f : J → I) : Small (fun j => r (f j)) (fun j => b (f j)) :=
  let ⟨k,hk⟩ := h;⟨k,fun _ => hk _⟩

theorem add (h : Small r a) (g : Small r b) : Small r (fun i => a i+b i) := by
  obtain ⟨k,hk⟩ := h;obtain ⟨l,hl⟩ := g
  refine ⟨k+l+1,fun i => ?_⟩
  have h₁ := (hk i).trans (Nat.pow_le_pow_right (by omega) (show k ≤ k+l by omega))
  have h₂ := (hl i).trans (Nat.pow_le_pow_right (by omega) (show l ≤ k+l by omega))
  rw [pow_succ]
  exact le_trans (by omega : a i+b i ≤ (r i+2)^(k+l)*2) (Nat.mul_le_mul_left _ (by omega))

theorem mul (h : Small r a) (g : Small r b) : Small r (fun i => a i*b i) := by
  obtain ⟨k,hk⟩ := h;obtain ⟨l,hl⟩ := g
  exact ⟨k+l,fun i => by rw [pow_add];exact Nat.mul_le_mul (hk i) (hl i)⟩

theorem pow (h : Small r a) (n : ℕ) : Small r (fun i => a i^n) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*n,fun i => by rw [pow_mul];exact Nat.pow_le_pow_left (hk i) _⟩

theorem trans (h : Small r a) (g : Small a b) : Small r b :=
  let ⟨k,hk⟩ := g;((h.add (const _ 2)).pow k).mono hk

theorem ite (h : Small r a) (g : Small r b) (p : I → Prop) [DecidablePred p] :
    Small r (fun i => if p i then a i else b i) :=
  (h.add g).mono fun i => by split <;> omega

theorem of_parts {p : I → Prop} (h : Small (fun i : Subtype p => r i.val) (fun i => a i.val))
    (g : Small (fun i : {i // ¬p i} => r i.val) (fun i => a i.val)) : Small r a := by
  obtain ⟨k,hk⟩ := h;obtain ⟨l,hl⟩ := g
  refine ⟨k+l,fun i => ?_⟩
  by_cases hi : p i
  · exact (hk ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (hl ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem add_right (h : Small r a) (n : ℕ) : Small r (fun i => a i+n) := h.add (const _ _)
theorem scale (h : Small r a) (n : ℕ) : Small r (fun i => n*a i) := (const _ _).mul h

end Small

def Linear (r n a : I → ℕ) := ∃ k : ℕ,∀ i,a i ≤ (n i+1)*(r i+2)^k

namespace Linear
variable {n : I → ℕ}

theorem mul (h : Small r a) : Linear r n (fun i => n i*a i) :=
  let ⟨k,hk⟩ := h;⟨k,fun i => Nat.mul_le_mul (Nat.le_succ _) (hk i)⟩

theorem small (h : Small r a) : Linear r n a := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => (hk i).trans (Nat.le_mul_of_pos_left _ (by omega))⟩

theorem add (h : Linear r n a) (g : Linear r n b) : Linear r n (fun i => a i+b i) := by
  obtain ⟨k,hk⟩ := h;obtain ⟨l,hl⟩ := g
  obtain ⟨s,hs⟩ := Small.add (r := r) (a := fun i => (r i+2)^k) (b := fun i => (r i+2)^l) ⟨k,fun _ => le_rfl⟩ ⟨l,fun _ => le_rfl⟩
  refine ⟨s,fun i => (Nat.add_le_add (hk i) (hl i)).trans ?_⟩
  rw [← Nat.mul_add];exact Nat.mul_le_mul_left _ (hs i)

theorem mono (h : Linear r n b) (ha : ∀ i,a i ≤ b i) : Linear r n a :=
  let ⟨k,hk⟩ := h;⟨k,fun i => (ha i).trans (hk i)⟩

theorem times (h : Linear r n a) (g : Small r b) : Linear r n (fun i => a i*b i) := by
  obtain ⟨k,hk⟩ := h;obtain ⟨l,hl⟩ := g
  exact ⟨k+l,fun i => by rw [pow_add,← Nat.mul_assoc];exact Nat.mul_le_mul (hk i) (hl i)⟩

end Linear


end JointAreaLaws.Code
