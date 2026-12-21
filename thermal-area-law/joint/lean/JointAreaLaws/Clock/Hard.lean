import JointAreaLaws.Clock.Sectors

/-! Hard clock constraints. The tests enforce syntax and lock exclusion,
initialize the private bits and charge a repeated address at the terminal
comparison. Every predicate will be placed on at most two sites. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Tree Rune Lower
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096

inductive Penalty (m : ℕ)
  | sync | finish
  | pair (j : Fin m)
  | block (b : Bool)
  | initial (i : Pos m)
  | reject
  deriving Fintype, DecidableEq

abbrev Item (m : ℕ) := Penalty m ⊕ Cmd m

variable {R : Type} {m n : ℕ} (e : Joint R m n)
def point (e : Joint R m n) (b : Bool) := if b then up e else down e

def conflict (y : World R m n) (b : Bool) :=
  locked e (y e) (point e b) ∧ ∃ f,f ≠ e ∧ locked f (y f) (point e b)

def trigger (z : Raw R m n) : Penalty m → Prop
  | .sync => (z.1 e).2 ≠ decide ((z.1 e).1 0 ≠ future)
  | .finish => (z.1 e).1 (Fin.last m) = past
  | .pair j => ¬follows ((z.1 e).1 j.castSucc) ((z.1 e).1 j.succ)
  | .block b => conflict e z.1 b
  | .initial i => (z.1 e).1 i = future ∧ z.2.2 e i ≠ (false,false)
  | .reject => (z.1 e).1 (Fin.last m) = head .compare true ∧ (z.2.2 e (Fin.last m)).2 = false

def bad (e : Joint R m n) (z : Raw R m n) := ∃ i,trigger e z i
instance (e : Joint R m n) (z) : Decidable (bad e z) := Classical.propDecidable _

theorem not_bad {z : Raw R m n} (h : ¬bad e z) : good z.1 e := by
  have hl : legal (z.1 e) := by
    refine ⟨of_not_not (fun hh => h ⟨.sync,hh⟩),fun hh => h ⟨.finish,hh⟩,
      fun i => of_not_not fun hh => h ⟨.pair i,hh⟩⟩
  refine ⟨hl,fun hh => ?_⟩
  obtain ⟨s,hs⟩ := (legal_decompose hl).resolve_left hh
  intro f hf v hv ht
  have hk : locked e (z.1 e) v := by rw [hs,locks];exact hv
  rcases hv with h₁|h₁
  · subst v;exact h ⟨.block true,hk,f,hf,ht⟩
  subst v;exact h ⟨.block false,hk,f,hf,ht⟩

theorem idle_bad {z : Raw R m n} (h : z.1 e = idle m) (hu : z.2.2 e ≠ clean m) :
    bad e z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact ⟨.initial i,by rw [h];rfl,hi⟩

theorem no_conflict {y : World R m n} (hy : compatible y) (b : Bool) : ¬ conflict e y b := by
  rintro ⟨he,f,hf,h⟩
  have hi : y e ≠ idle m := by intro ha;rw [ha] at he;exact unlocked _ _ he
  exact (hy e).2 hi f hf _ (locked_inc he) h

instance rawNonempty : Nonempty (Raw R m n) :=
  ⟨(fun _ => idle m,fun _ => empty m,fun _ => clean m)⟩

variable [Fintype R] [DecidableEq R]

def hardTerm (q : ℝ) (hq : |q| ≤ 1) : Item m → Op (Raw R m n)
  | .inl p => filterOp (fun z => trigger e z p)
  | .inr g => (g.instruction q hq e).term

def hard (q : ℝ) (hq : |q| ≤ 1) := ∑ i,hardTerm e q hq i

variable {q : ℝ} (hq : |q| ≤ 1)

theorem hard_norm (i : Item m) : ‖hardTerm e q hq i‖ ≤ 4 := by
  cases i
  · exact (filter_small _).trans (by norm_num)
  exact Step.norm_term _

theorem hard_star (i : Item m) : (hardTerm e q hq i)ᴴ = hardTerm e q hq i := by
  cases i
  · exact filter_adjoint _
  exact Step.adjoint _

variable (v : Raw R m n → ℂ)

theorem hardTerm_nn (i : Item m) : 0 ≤ form (hardTerm e q hq i) v := by
  classical
  cases i with
  | inl p =>
    rw [hardTerm,filter_form]
    exact sum_nonneg fun _ _ => by split;exact sq_nonneg _;exact le_rfl
  | inr g =>
    rw [hardTerm,Step.form_term]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem hard_nn : 0 ≤ form (hard e q hq) v := by
  rw [hard,form_sum];exact sum_nonneg fun i _ => hardTerm_nn e hq v i

set_option maxHeartbeats 1200000 in
theorem hard_step (g : Cmd m) :
    form (g.instruction q hq e).term v ≤ form (hard e q hq) v := by
  rw [hard,form_sum]
  have ht := single_le_sum (f := fun i => form (hardTerm e q hq i) v) (fun i _ =>
    hardTerm_nn e hq v i) (mem_univ (Sum.inr g))
  dsimp only at ht
  rw [hardTerm] at ht
  exact ht

theorem hard_bad :
    (∑ z, if bad e z then ‖v z‖^2 else 0) ≤ form (hard e q hq) v := by
  classical
  rw [hard,form_sum,Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => hardTerm_nn _ _ _ _)
  simp only [hardTerm,filter_form]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  have hh (p : Penalty m) : 0 ≤ (if trigger e z p then ‖v z‖^2 else (0:ℝ)) := by
    split;exact sq_nonneg _;exact le_rfl
  split
  · rename_i h
    obtain ⟨p,hp⟩ := h
    exact le_trans (le_of_eq (if_pos hp).symm) (single_le_sum (fun i _ => hh i) (mem_univ p))
  exact sum_nonneg fun _ _ => hh _

end JointAreaLaws.Clock
