import JointAreaLaws.Fold.Wiring

/-! The finite coordinate walk as a sequence of deterministic single moves. Stopping early is equivalent to repeating the final state. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {X A J : Type} {m n : ℕ}

def move (menu : X → List X) (s : X → ℤ) (x : X) :=
  (Search.test s (s x) (menu x)).1.getD x

theorem iterate (menu : X → List X) (s : X → ℤ) (n : ℕ) (x : X) :
    (Search.run menu s n x).1 = (move menu s)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,move,Search.run]
    cases he : Search.test s (s x) (menu x) with
    | mk y t =>
      cases y with
      | some y =>
        simpa using ih y
      | none =>
        have hz : move menu s x = x := by rw [move,he];rfl
        exact (Function.iterate_fixed hz n).symm

theorem picked (menu : X → List X) (s : X → ℤ) (x : X) :
    move menu s x = x ∨ move menu s x ∈ menu x := by
  have ht := (Search.test_spec s (s x) (menu x)).2.1
  unfold move
  cases he : (Search.test s (s x) (menu x)).1 with
  | none => exact Or.inl rfl
  | some y => exact Or.inr (ht _ he).1

def candidate (a : X → A) (s : X → ℤ) (c : ℤ) (y : X) :=
  (decide (s y + 4 ≤ c),a y)

theorem first_choice (a : X → A) (s : X → ℤ) (c : ℤ) (l : List X) (x : X) (u : Bool × A) :
    ((((l.map (candidate a s c)).filter Prod.fst) ++ [(true,a x)]).headD u).2 =
      a ((Search.test s c l).1.getD x) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.filter_cons,Search.test]
    by_cases h : s y+4 ≤ c
    · simp [candidate,h]
    simp only [candidate,if_false,h]
    cases he : Search.test s c l with
    | mk v t => rw [he] at ih;exact ih

def Bound (n : ℕ) (v : Counts J) := ∀ j,(v j).natAbs ≤ n

theorem Bound.zero (J : Type) : Bound 0 (0 : Counts J) := fun _ => le_rfl

theorem Bound.mono {v : Counts J} (hv : Bound m v) (h : m ≤ n) :
    Bound n v := fun j => (hv j).trans h

variable [DecidableEq J]
theorem Bound.add {v : Counts J} (hv : Bound n v) (j : J) {a : ℤ} (ha : a.natAbs ≤ 1) :
    Bound (n+1) (changeAt v j a) := by
  intro i
  by_cases h : i = j
  · subst i;simp only [changeAt,Function.update_self]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hv _) ha)
  rw [changeAt,Function.update_of_ne h]
  exact (hv _).trans (Nat.le_succ _)

theorem Bound.near {v w : Counts J} (hv : Bound n v) {l : List J}
    (h : w = v ∨ w ∈ neighbors l v) : Bound (n+1) w := by
  rcases h with rfl|h
  · exact hv.mono (Nat.le_succ _)
  rw [neighbors,List.mem_append] at h
  rcases h with h|h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;> exact hv.add _ (by decide)

def state (l : List J) (s : Counts J → ℤ) (k : ℕ) := (minimizes l s k).1
def Asked (l : List J) (s : Counts J → ℤ) (n : ℕ) (v : Counts J) :=
  ∃ k < n,v = state l s k ∨ v ∈ neighbors l (state l s k)

theorem state_next (l : List J) (s : Counts J → ℤ) (k : ℕ) :
    state l s (k+1) = move (neighbors l) s (state l s k) := by
  unfold state minimizes
  rw [iterate,iterate,Function.iterate_succ_apply']

theorem state_bound (l : List J) (s : Counts J → ℤ) (k : ℕ) : Bound k (state l s k) := by
  induction k with
  | zero => exact Bound.zero _
  | succ k ih => rw [state_next];exact ih.near (picked ..)

theorem Asked.bound {l : List J} {s : Counts J → ℤ} {v : Counts J}
    (h : Asked l s n v) : Bound n v :=
  let ⟨_,hk,he⟩ := h;((state_bound _ _ _).near he).mono hk


end JointAreaLaws.Walk
