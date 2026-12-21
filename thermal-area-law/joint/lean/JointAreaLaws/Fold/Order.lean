import JointAreaLaws.Engine.Probe

/-! Ordered contraction trees with an empty segment. The position of each numerical leaf is preserved, even though the product is rounded after every binary multiplication. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {J A B : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {p q m r : ℕ} {l s : List (Block J)} {v w : Option (Block J)}

def compose (p : ℕ) : Option (Block J) → Option (Block J) → Option (Block J)
  | none,w => w
  | some v,none => some v
  | some v,some w => some (v.mul w p)

inductive Ordered (p : ℕ) : List (Block J) → Option (Block J) → Prop
  | empty : Ordered p [] none
  | leaf (x) : Ordered p [x] (some x)
  | join {l s v w} : Ordered p l v → Ordered p s w →
      Ordered p (l++s) (compose p v w)

theorem split {R : A → B → Prop} {l : List A} {u v : List B}
    (h : List.Forall₂ R l (u++v)) : ∃ a b,l = a++b ∧ List.Forall₂ R a u ∧ List.Forall₂ R b v := by
  induction u generalizing l with
  | nil => exact ⟨[],l,rfl,.nil,h⟩
  | cons x u ih =>
    cases h with
    | @cons a _ t _ hx ht =>
      obtain ⟨r,s,rfl,hr,hs⟩ := ih ht
      exact ⟨a::r,s,rfl,.cons hx hr,hs⟩

def Covers (p q : ℕ) (L : List (Source J)) : Option (Block J) → Prop
  | none => L = []
  | some v => Tree p q L v

namespace Ordered

omit [Nonempty J] [DecidableEq J] in
theorem nil_iff (h : Ordered p l v) : l = [] ↔ v = none := by
  induction h with
  | empty => simp
  | leaf => simp
  | @join l s v w _ _ a b =>
    cases v <;> cases w <;> simp [a,b,compose]

omit [Nonempty J] in
theorem cover (h : Ordered p l v) {L : List (Source J)} (hl : List.Forall₂ (Leaf p q) L l) :
    Covers p q L v := by
  induction h generalizing L with
  | empty => cases hl;rfl
  | leaf x =>
    cases hl with
    | cons h t => cases t;exact Numeric.Tree.leaf h
  | @join l s v w _ _ a b =>
    obtain ⟨r,t,rfl,hr,ht⟩ := split hl
    have ha := a hr;have hb := b ht
    cases v <;> cases w <;> simp only [Covers,compose] at ha hb ⊢
    · simp [ha,hb]
    · simpa [ha] using hb
    · simpa [hb] using ha
    exact .node ha hb

omit [Nonempty J] in
theorem tree {L : List (Source J)} (h : Ordered p l v) (hl : List.Forall₂ (Leaf p q) L l)
    (hn : l ≠ []) (z : Block J) : Tree p q L (v.getD z) := by
  have ht := h.cover hl
  cases v with
  | none => exact (hn (h.nil_iff.mpr rfl)).elim
  | some _ => exact ht

omit [Nonempty J] in
theorem from_table {n : ℕ} {A : Fin n → Source J} {B : Fin n → Block J}
    (h : Ordered p (List.ofFn B) v) (hl : ∀ i,Leaf p q (A i) (B i)) (hn : 0 < n)
    (z : Block J) : Tree p q (List.ofFn A) (v.getD z) := by
  apply h.tree _ _ z
  · refine List.forall₂_iff_get.mpr ⟨by simp,?_⟩
    intro i hi hj
    simpa using hl ⟨i,by simpa using hi⟩
  rw [← List.length_pos_iff,List.length_ofFn];exact hn

end Ordered

structure Safe (m q : ℕ) (b : Block J) : Prop where
  digits : b.Small m
  power : b.power.natAbs ≤ q

omit [DecidableEq J] [Fintype J] [Nonempty J] in
theorem Safe.small {b : Block J} (h : Safe m q b) (h' : q ≤ r) : Safe m r b :=
  ⟨h.digits,h.power.trans h'⟩

omit [DecidableEq J] in
theorem Safe.mul {x y : Block J} (h : Safe m q x) (g : Safe m r y) (hp : p ≤ m) :
    Safe m (q+r+Block.stepBits J m) (x.mul y p) := by
  have hh := Block.shift_le p _ _ (by unfold Block.stepBits;omega)
    (h.digits.multiply g.digits)
  constructor
  · intro i j
    exact (Block.mul_small x y p i j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hp) (by norm_num))
  have ha := h.power;have hb := g.power
  simp only [Block.mul,Block.rounded,Block.rawProduct] at *
  omega

omit [DecidableEq J] in
theorem Ordered.bounded (h : Ordered p l v) (hp : p ≤ m)
    (hx : ∀ x ∈ l,Safe m q x) :
    ∀ x ∈ v,Safe m (l.length*(q+Block.stepBits J m)) x := by
  have hh : ∀ x ∈ v,Safe m (l.length*(q+Block.stepBits J m)-Block.stepBits J m) x := by
    induction h with
    | empty => simp
    | leaf x =>
      simp only [Option.mem_def,Option.some.injEq,List.length_singleton,one_mul,
        Nat.add_sub_cancel]
      exact fun y he => he ▸ hx x (by simp)
    | @join l s v w ha hb ih ig =>
      have hu := ih (fun x e => hx _ (List.mem_append_left _ e))
      have ht := ig (fun x e => hx _ (List.mem_append_right _ e))
      cases v <;> cases w <;> simp only [compose,Option.mem_def,Option.some.injEq] at hu ht ⊢
      · simp
      · rintro _ rfl;exact (ht _ rfl).small
          (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by simp)) _)
      · rintro _ rfl;exact (hu _ rfl).small
          (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by simp)) _)
      rintro _ rfl
      have hl : 0 < l.length := List.length_pos_iff.mpr (fun e => by have := ha.nil_iff.mp e;contradiction)
      have hs : 0 < s.length := List.length_pos_iff.mpr (fun e => by have := hb.nil_iff.mp e;contradiction)
      apply ((hu _ rfl).mul (ht _ rfl) hp).small
      rw [List.length_append,Nat.add_mul]
      have hh := Nat.le_mul_of_pos_left (q+Block.stepBits J m) hl
      have hk := Nat.le_mul_of_pos_left (q+Block.stepBits J m) hs
      omega
  exact fun x hx => (hh x hx).small (Nat.sub_le _ _)


end JointAreaLaws.Fold
