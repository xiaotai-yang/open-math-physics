import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Boolean gradients on a finite square with free edges

Each vertex has two outgoing bonds. At the upper and right boundaries
we close the missing bond into a self-loop, which never contributes
energy. This makes all edge coordinates have the same type.
-/
namespace Gibbs.Peierls
open Finset
abbrev Index (n : ℕ) := Fin (n+1)
abbrev Vertex (n : ℕ) := Index n × Index n
abbrev Bond (n : ℕ) := Bool × Vertex n
abbrev Spins (n : ℕ) := Vertex n → Bool
variable {n : ℕ}

def nextI (i : Index n) : Index n := ⟨min (i.val+1) n,by omega⟩

lemma step (i : Fin n) : nextI i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.min_eq_left i.isLt

lemma step_bounds (i : Index n) : i.val ≤ (nextI i).val ∧ (nextI i).val ≤ i.val+1 := by
  simp only [nextI]
  omega

def hor (i j : Index n) : Bond n := (false,i,j)
def ver (i j : Index n) : Bond n := (true,i,j)

def dest (e : Bond n) : Vertex n :=
  if e.1 then (e.2.1,nextI e.2.2) else (nextI e.2.1,e.2.2)

def diff (σ : Spins n) (e : Bond n) := σ e.2 ^^ σ (dest e)
def walls (σ : Spins n) := univ.filter fun e => diff σ e = true

@[simp] lemma mem_walls (σ : Spins n) (e : Bond n) :
    e ∈ walls σ ↔ diff σ e = true := by simp [walls]

lemma wall_iff (σ : Spins n) (e : Bond n) :
    e ∈ walls σ ↔ σ e.2 ≠ σ (dest e) := by
  rw [mem_walls,diff]
  cases σ e.2 <;> cases σ (dest e) <;> decide

lemma diff_hor (σ : Spins n) (i j : Index n) :
    diff σ (hor i j) = (σ (i,j) ^^ σ (nextI i,j)) := rfl

lemma diff_ver (σ : Spins n) (i j : Index n) :
    diff σ (ver i j) = (σ (i,j) ^^ σ (i,nextI j)) := rfl

def bit (C : Finset (Bond n)) (e : Bond n) : Bool := decide (e ∈ C)

@[simp] lemma bit_true {C : Finset (Bond n)} {e : Bond n} :
    bit C e = true ↔ e ∈ C := decide_eq_true_iff

@[simp] lemma bit_false {C : Finset (Bond n)} {e : Bond n} :
    bit C e = false ↔ e ∉ C := decide_eq_false_iff_not

@[simp] lemma bit_walls (σ : Spins n) (e : Bond n) : bit (walls σ) e = diff σ e := by
  simp [bit]

def toggle (σ τ : Spins n) : Spins n := fun x => σ x ^^ τ x

lemma toggle_twice (σ τ : Spins n) : toggle (toggle σ τ) τ = σ := by
  funext x
  simp [toggle]

lemma diff_toggle (σ τ : Spins n) (e : Bond n) :
    diff (toggle σ τ) e = (diff σ e ^^ diff τ e) := by
  simp only [diff,toggle]
  cases σ e.2 <;> cases τ e.2 <;> cases σ (dest e) <;> cases τ (dest e) <;> decide

lemma walls_toggle {σ τ : Spins n} (h : walls τ ⊆ walls σ) :
    walls (toggle σ τ) = walls σ \ walls τ := by
  ext e
  have k := @h e
  simp only [mem_sdiff,mem_walls,diff_toggle] at k ⊢
  revert k
  cases diff σ e <;> cases diff τ e <;> decide

def Separates (i : Index n) (σ : Spins n) := σ (0,0) ≠ σ (i,0)

lemma Separates.toggle {i : Index n} {σ τ : Spins n}
    (h : Separates i σ) (u : ¬Separates i τ) : Separates i (toggle σ τ) := by
  have v : τ (0,0) = τ (i,0) := not_not.mp u
  simpa only [Separates,Peierls.toggle,v,ne_eq,Bool.xor_left_inj] using h

end Gibbs.Peierls
