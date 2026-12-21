import JointAreaLaws.Core.Cost
import Mathlib.Data.Fintype.Sigma

/-! A complete binary address tree. A prefix is stored with its length,
so the two edges leaving a node are indexed by one more bit. -/
noncomputable section
namespace JointAreaLaws.Tree
open Finset Equiv

abbrev Key (m : ℕ) := Fin m → Bool
abbrev Node (m : ℕ) := Σ d : Fin (m+1),Key d.val
abbrev Branch (m : ℕ) := Σ d : Fin m,Key d.val × Bool

variable {m : ℕ}

theorem key_card (m : ℕ) : Fintype.card (Key m) = 2^m := by simp [Key]

def root (m : ℕ) : Node m := ⟨0,fun _ => false⟩
def leaf (i : Key m) : Node m := ⟨Fin.last m,i⟩

def parent (e : Branch m) : Node m := ⟨e.1.castSucc,e.2.1⟩
def child (e : Branch m) : Node m := ⟨e.1.succ,Fin.snoc e.2.1 e.2.2⟩
def color (e : Branch m) := e.2.2
def depth (u : Node m) := u.1.val
@[simp] theorem depth_root : depth (root m) = 0 := rfl
@[simp] theorem depth_leaf (i : Key m) : depth (leaf i) = m := rfl
@[simp] theorem depth_parent (e : Branch m) : depth (parent e) = e.1.val := rfl
@[simp] theorem depth_child (e : Branch m) : depth (child e) = e.1.val+1 := rfl

theorem leaf_inj : Function.Injective (leaf (m := m)) := by
  intro i j h;exact eq_of_heq (Sigma.mk.inj h).2

theorem child_inj : Function.Injective (child (m := m)) := by
  rintro ⟨d,p,b⟩ ⟨d',p',b'⟩ h
  have he : d.succ = d'.succ := congrArg Sigma.fst h
  have hd : d = d' := Fin.succ_injective _ he
  subst d'
  have ht : (Fin.snoc p b : Key (d.val+1)) = Fin.snoc p' b' := eq_of_heq (Sigma.mk.inj h).2
  have hp : p = p' := funext fun i => by simpa using congrFun ht i.castSucc
  have hb : b = b' := by simpa using congrFun ht (Fin.last d.val)
  rw [hp,hb]

theorem parent_inj {e f : Branch m} (h : parent e = parent f) (hc : color e = color f) : e = f := by
  obtain ⟨d,p,b⟩ := e
  obtain ⟨d',p',b'⟩ := f
  have he : d.castSucc = d'.castSucc := congrArg Sigma.fst h
  have hd : d = d' := Fin.ext (congrArg (@Fin.val (m+1)) he)
  subst d'
  have hp : p = p' := eq_of_heq (Sigma.mk.inj h).2
  change b = b' at hc
  rw [hp,hc]

theorem node_cases (v : Node m) : v = root m ∨ ∃ e,child e = v := by
  obtain ⟨d,p⟩ := v
  cases d using Fin.cases with
  | zero =>
    left
    exact congrArg (Sigma.mk (β := fun d : Fin (m+1) => Key d.val) 0) (funext fun i => Fin.elim0 i)
  | succ d =>
    right
    refine ⟨⟨d,(fun i => p i.castSucc),p (Fin.last _)⟩,?_⟩
    apply congrArg (Sigma.mk d.succ)
    funext i
    cases i using Fin.lastCases <;> simp

theorem child_ne_root (e : Branch m) : child e ≠ root m :=
  fun h => by have := congrArg depth h;simp at this

def nodes (m : ℕ) : Unit ⊕ Branch m ≃ Node m := by
  apply Equiv.ofBijective (Sum.elim (fun _ => root _) child)
  constructor
  · rintro (x|x) (y|y) h
    · simp
    · exact (child_ne_root y h.symm).elim
    · exact (child_ne_root x h).elim
    exact congrArg Sum.inr (child_inj h)
  intro v
  rcases node_cases v with e|⟨x,rfl⟩
  · exact ⟨Sum.inl (),e.symm⟩
  exact ⟨Sum.inr x,rfl⟩

theorem sum_nodes {M : Type} [AddCommMonoid M] (f : Node m → M) :
    ∑ u, f u = f (root m) + ∑ e,f (child e) := by
  rw [← (nodes m).sum_comp,Fintype.sum_sum_type,Fintype.sum_unique];rfl

theorem sum_levels {M : Type} [AddCommMonoid M] (f : Node m → M) :
    (∑ e : Branch m, f (child e)) = ∑ d : Fin m, ∑ p : Key (d.val+1), f ⟨d.succ,p⟩ := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro d _
  let e : Key d.val × Bool ≃ Key (d.val+1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))
  exact Equiv.sum_comp e (fun p => f ⟨d.succ,p⟩)

def belongs (v : Node m) (i : Key m) : Prop :=
  ∀ j : Fin v.1.val, i ⟨j.val,by omega⟩ = v.2 j

instance (v : Node m) (i : Key m) : Decidable (belongs v i) := by unfold belongs;infer_instance

@[simp] theorem belongs_root (i : Key m) : belongs (root m) i := fun j => Fin.elim0 j

theorem belongs_leaf (i j : Key m) : belongs (leaf j) i ↔ i = j :=
  ⟨fun h => funext fun k => h k,fun h k => by subst i;rfl⟩

theorem belongs_child (e : Branch m) (i : Key m) :
    belongs (child e) i ↔ belongs (parent e) i ∧ i e.1 = color e := by
  obtain ⟨d,p,b⟩ := e
  constructor
  · intro h
    constructor
    · intro j
      change Fin d.val at j
      have he := h j.castSucc
      simpa only [child,Fin.snoc_castSucc] using he
    · have he := h (Fin.last d.val)
      simpa only [child,Fin.snoc_last] using he
  · rintro ⟨h,he⟩ j
    change Fin (d.val+1) at j
    cases j using Fin.lastCases with
    | last => simpa only [child,Fin.snoc_last] using he
    | cast k => simpa only [child,Fin.snoc_castSucc] using h k

def sector (v : Node m) := univ.filter (belongs v)
theorem sector_card (v : Node m) : (sector v).card * 2^(depth v) ≤ 2^m := by
  let tail (i : ↥(sector v)) : Key (m-depth v) := fun j =>
    i.val ⟨v.1.val+j.val,by have := j.isLt;unfold depth at this; omega⟩
  have hi : Function.Injective tail := by
    intro i j h
    have hx := (mem_filter.mp i.property).2
    have hy := (mem_filter.mp j.property).2
    apply Subtype.ext
    funext k
    by_cases he : k.val < v.1.val
    · exact (hx ⟨k.val,he⟩).trans (hy ⟨k.val,he⟩).symm
    let r : Fin (m-depth v) := ⟨k.val-v.1.val,by unfold depth;omega⟩
    have hr := congrFun h r
    have hk : v.1.val+r.val = k.val := Nat.add_sub_of_le (by omega)
    simp only [tail,hk] at hr
    exact hr
  have hc := Fintype.card_le_of_injective tail hi
  rw [Fintype.card_coe,key_card] at hc
  apply (Nat.mul_le_mul_right _ hc).trans_eq
  rw [← pow_add,Nat.sub_add_cancel (show depth v ≤ m by unfold depth;omega)]

end JointAreaLaws.Tree
