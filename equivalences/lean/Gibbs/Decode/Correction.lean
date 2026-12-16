import Gibbs.Decode.Probability
import Gibbs.Gluing.Peel

/-! # Deterministic corrections for separated components -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

local instance : Std.Commutative (combine (Λ := Λ)) := ⟨Parity.swap⟩
local instance : Std.Associative (combine (Λ := Λ)) := ⟨Parity.assoc⟩

def CanFix (Z : Code Λ) (C : Region d) (s : Bits Λ) :=
  Z.read s = C ∧ Lives (hood Λ C (120*C.card)) s

def fix (Z : Code Λ) (C : Region d) :=
  if h : ∃ s, CanFix Z C s then Classical.choose h else zeros Λ

lemma fixed (u : ∃ s, CanFix Z C s) : CanFix Z C (fix Z C) := by
  rw [fix,dif_pos u]
  exact Classical.choose_spec u

def collect (Z : Code Λ) (P : Finset (Region d)) :=
  Finset.fold combine (zeros Λ) (fix Z) P

lemma add_fix (Z : Code Λ) {P : Finset (Region d)} (q : C ∉ P) :
    collect Z (insert C P) = fix Z C ⊻ collect Z P := fold_insert q

lemma empty_fix (Z : Code Λ) : collect Z ∅ = zeros Λ := fold_empty

lemma collect_read {P : Finset (Region d)}
    (u : ∀ C ∈ P, CanFix Z C (fix Z C)) (l : Packed (grid id R) P) :
    Z.read (collect Z P) = flat P := by
  induction P using Finset.induction_on with
  | empty => simp [empty_fix,flat]
  | @insert C P j ih =>
    have a := subset_insert C P
    have g : Disjoint C (flat P) := by
      refine disjoint_left.mpr fun x i t => ?_
      obtain ⟨D,v,w⟩ := mem_flat.mp t
      exact disjoint_left.mp (l _ (mem_insert_self _ _) _ (a v)
        (fun e => j (e.symm ▸ v))).disjoint i w
    rw [add_fix _ j,Z.plus,(u _ (mem_insert_self _ _)).1,
      ih (fun _ i => u _ (a i)) (l.shrink a),add_parts g,flat,flat,biUnion_insert]
    rfl

lemma restrict_collect {x : Λ} {P Q : Finset (Region d)}
    (u : ∀ C ∈ P, C ∉ Q → fix Z C x = false) :
    collect Z P x = collect Z (P ∩ Q) x := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert C P j ih =>
    rw [add_fix _ j,at_add,ih (fun _ i => u _ (mem_insert_of_mem i))]
    by_cases a : C ∈ Q
    · rw [insert_inter_of_mem a,add_fix _ (by simp [j]),at_add]
    · rw [insert_inter_of_notMem a,u _ (mem_insert_self _ _) a,Bool.false_xor]


end Gibbs.Decode
