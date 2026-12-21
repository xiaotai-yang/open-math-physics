import JointAreaLaws.Fold.Summary

/-! Closing an interval, including a single site and the wrap-around link. Every input to the final tree is an adjacent pair in the intended cyclic order. -/
noncomputable section
namespace JointAreaLaws.Fold
open Bits Code Finset Gibbs Matrix Real Numeric
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {X J : Type} {p m q : ℕ} {W : X → X → Block J} {l : List X} {u : Summary X J}

def cycle (W : X → X → Block J) (l : List X) := l.zipWith W (l.rotate 1)

theorem last (W : X → X → Block J) (x y : X) (l : List X) :
    (x::l).zipWith W (l++[y]) = links W (x::l) ++ [W (l.getLast?.getD x) y] := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.zipWith_cons_cons,ih,links_cons,List.cons_append,List.getLast?_cons]
    rfl

theorem rotate_mod (i : Fin m) : (finRotate m i).val = (i.val+1)%m := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    split
    · rename_i h;subst i;simp
    rename_i h
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))).symm

theorem circle (W : X → X → Block J) (s : Fin m → X) :
    cycle W (List.ofFn s) = List.ofFn (fun i => W (s i) (s (finRotate m i))) := by
  apply List.ext_getElem
  · simp [cycle]
  intro i h g
  simp only [cycle,List.getElem_zipWith,List.getElem_rotate,List.getElem_ofFn]
  congr 2
  apply Fin.ext
  simp [rotate_mod]

variable [Fintype J]

theorem correct.finish (h : correct W p l u) : Ordered p (cycle W l) (Fold.finish W p u) := by
  rcases u with _|⟨a,b,v⟩
  · change l = [] at h;subst l;exact .empty
  obtain ⟨ha,hb,hv⟩ := h
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp ha
  rw [List.getLast?_cons,Option.some.injEq] at hb
  rw [cycle,List.rotate_cons_succ _ _ 0,List.rotate_zero,last,hb]
  exact hv.join (.leaf _)

def nilBlock (J : Type) : Block J := ⟨0,0⟩
def product (W : X → X → Block J) (p : ℕ) (u : Summary X J) :=
  (finish W p u).getD (nilBlock J)

variable [DecidableEq J]

theorem correct.certify {x : Fin m → X} (h : correct W p (List.ofFn x) u) (hm : 0 < m)
    {L : Fin m → Source J} (hl : ∀ i,Leaf p q (L i) (W (x i) (x (finRotate m i)))) :
    Numeric.Tree p q (List.ofFn L) (product W p u) := by
  have he := h.finish
  rw [circle] at he
  exact he.from_table hl hm _

def centered (W : X → X → Block J) (p : ℕ) (l : List X) (x : X) (r : List X) :=
  product W p (join W p (join W p (forward W p l) (single J x)) (backward W p r))

theorem centered_tree {x : Fin m → X} {l r : List X} {a : X}
    (h : List.ofFn x = l ++ a::r) (hm : 0 < m) {L : Fin m → Source J}
    (hl : ∀ i,Leaf p q (L i) (W (x i) (x (finRotate m i)))) :
    Numeric.Tree p q (List.ofFn L) (centered W p l a r) := by
  apply correct.certify _ hm hl
  rw [h,show l ++ a::r = (l++[a])++r by simp]
  exact ((forward_correct _ _ _).join (.single _ _ _)).join (backward_correct _ _ _)


end JointAreaLaws.Fold
