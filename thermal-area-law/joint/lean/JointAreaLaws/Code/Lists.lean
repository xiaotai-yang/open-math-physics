import JointAreaLaws.Code.Iteration

/-! Boolean tests, list decomposition and length bounds used by bounded recursion. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Script
variable {I A B : Type} [Format A] [Format B] {C : Context I} {r : I → ℕ}
    {l : I → List A} {x y : I → Bool} {f : I → A} {g : I → List A}

def ahead (l : List A) : Bool := !l.isEmpty

theorem head_bit (l : List A) (a b c d : Word) :
    peek (top (state (bits l++a) b c d)) = ahead l := by
  cases l <;> rfl

namespace Calc

theorem bool_map (h : Calc C x) (p : Bool → A) : Calc C fun i => p (x i) :=
  h.cases _ ((const _ (p true)).congr fun i => by rw [i.property])
    ((const _ (p false)).congr fun i => by rw [Bool.eq_false_iff.mpr i.property])

theorem bool_map₂ (h : Calc C x) (k : Calc C y) (p : Bool → Bool → A) :
    Calc C fun i => p (x i) (y i) :=
  h.cases _ (((k.restrict _).bool_map (p true)).congr fun i => by rw [i.property])
    (((k.restrict _).bool_map (p false)).congr fun i => by rw [Bool.eq_false_iff.mpr i.property])

theorem not (h : Calc C x) : Calc C fun i => !x i := h.bool_map Bool.not
theorem and (h : Calc C x) (g : Calc C y) : Calc C fun i => x i && y i := h.bool_map₂ g (· && ·)
theorem or (h : Calc C x) (g : Calc C y) : Calc C fun i => x i || y i := h.bool_map₂ g (· || ·)

theorem full (h : Calc C l) : Calc C fun i => ahead (l i) := by
  obtain ⟨P,t,ht,hp⟩ := Executes.erase (scanner l) h.size
  refine h.apply ⟨branch peek (P ;;ₛ push true) (P ;;ₛ push false),_,(ht.add_right 1).add_right 1,?_⟩
  intro i a b c d
  have he := hp i a b c d
  have hu := head_bit (l i) a b c d
  dsimp only
  cases hg : ahead (l i)
  · rw [hg] at hu
    exact (he.seq (Prefix.prepend false a b c d)).no _ hu
  · rw [hg] at hu
    exact (he.seq (Prefix.prepend true a b c d)).yes _ hu

theorem uncons (h : Calc C fun i => f i :: g i) : Calc C fun i => (f i,g i) := by
  refine h.apply ⟨pop,_,Small.const _ 1,fun i => ?_⟩
  exact (Prefix.drop true).suffix (bits (f i,g i))

theorem decompose (h : Calc C l) (hn : ∀ i,l i ≠ []) :
    Calc C fun i => ((l i).head (hn i),(l i).tail) :=
  uncons (h.congr fun i => (List.cons_head_tail (hn i)).symm)

theorem first (h : Calc C l) (hn : ∀ i,l i ≠ []) :
    Calc C fun i => (l i).head (hn i) := (h.decompose hn).fst

theorem tail (h : Calc C l) : Calc C fun i => (l i).tail := by
  apply h.full.cases
  · exact ((h.restrict _).decompose (fun i => by
      have hh := i.property
      simp [ahead] at hh
      exact hh)).snd
  refine (const _ ([] : List A)).congr ?_
  intro i
  have hh := i.property
  simp [ahead] at hh
  simp [hh]

theorem headD (h : Calc C l) (a : A) : Calc C fun i => (l i).headD a := by
  apply h.full.cases
  · refine ((h.restrict _).first (fun i => by simpa [ahead] using i.property)).congr ?_
    intro i
    have he (u : List A) (hn : u ≠ []) : u.head hn = u.headD a := by
      cases u with
      | nil => contradiction
      | cons => rfl
    exact he _ _
  refine (const _ a).congr ?_
  intro i
  have hh := i.property
  simp [ahead] at hh
  simp [hh]

end Calc

theorem size_cons (hf : Size r f) (hg : Size r g) : Size r fun i => f i :: g i :=
  ((Size.bool r (fun _ => true)).prod (hf.prod hg))

theorem length_le {a : ℕ} (l : List A) (h : ∀ x ∈ l, (bits x).length ≤ a) :
    (bits l).length ≤ l.length*(a+1)+1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ht := ih fun y hy => h y (by simp [hy])
    have hx := h x (by simp)
    rw [bit_cons,List.length_append,List.length_cons,List.length_cons,Nat.succ_mul];omega

theorem Size.of_list {m b : I → ℕ} (hm : Small r m) (hb : Small r b)
    (hlen : ∀ i,(l i).length ≤ m i)
    (h : ∀ i,∀ x ∈ l i,(bits x).length ≤ b i) : Size r l :=
  ((hm.mul (hb.add_right 1)).add_right 1).mono fun i =>
    (length_le _ (h i)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hlen i)) _)

theorem sublist_len {l u : List A} (h : u.Sublist l) : (bits u).length ≤ (bits l).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [bit_cons,List.length_append,List.length_cons];omega
  | cons₂ _ _ ih => simp only [bit_cons,List.length_append,List.length_cons];omega

theorem Size.member (h : Size r l) (hx : ∀ i,f i ∈ l i) : Size r f := by
  refine Small.mono h fun i => ?_
  dsimp only
  have hh := sublist_len (List.singleton_sublist.mpr (hx i))
  simp only [bit_cons,List.length_append,List.length_cons] at hh;omega


end JointAreaLaws.Code
