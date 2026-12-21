set_option autoImplicit false

/-! A finite coordinate search driven only by integer scores. The
first acceptable move is deterministic for any fixed menu order.
The count records the number of evaluations actually requested. -/
namespace JointAreaLaws.Search

variable {X : Type}

def test (score : X → Int) (a : Int) : List X → Option X × Nat
  | [] => (none,0)
  | y::ys =>
    if score y + 4 ≤ a then (some y,1)
    else
      let (z,t) := test score a ys
      (z,t+1)

def run (menu : X → List X) (score : X → Int) : Nat → X → X × Nat
  | 0,x => (x,0)
  | n+1,x =>
    let (y,t) := test score (score x) (menu x)
    match y with
    | none => (x,t+1)
    | some z =>
      let (u,b) := run menu score n z
      (u,b+t+1)

theorem test_spec (score : X → Int) (a : Int) (xs : List X) :
    (test score a xs).2 ≤ xs.length ∧
    (∀ x,(test score a xs).1 = some x → x ∈ xs ∧ score x+4 ≤ a) ∧
    ((test score a xs).1 = none → ∀ x ∈ xs,a < score x+4) := by
  induction xs with
  | nil => simp [test]
  | cons x xs ih =>
    cases he : test score a xs with
    | mk y n =>
      rw [he] at ih
      rw [test]
      by_cases hx : score x + 4 ≤ a
      · simp [hx]
      simp only [hx,if_false,he,List.length_cons,List.mem_cons]
      refine ⟨Nat.succ_le_succ ih.1,fun z hz => ⟨Or.inr (ih.2.1 z hz).1,(ih.2.1 z hz).2⟩,?_⟩
      rintro hh u (rfl|hu)
      · omega
      exact ih.2.2 hh u hu

theorem run_steps (menu : X → List X) (score : X → Int) {m : Nat}
    (hm : ∀ x,(menu x).length ≤ m) (n : Nat) (x : X) :
    (run menu score n x).2 ≤ n*(m+1) := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    have ht := Nat.le_trans (test_spec score (score x) (menu x)).1 (hm x)
    cases he : test score (score x) (menu x) with
    | mk y t =>
      rw [he] at ht
      rw [run,he,Nat.succ_mul]
      cases y with
      | none => dsimp at *;omega
      | some z =>
        have hz := ih z
        cases hh : run menu score n z with
        | mk u b => rw [hh] at hz;simp only [hh];dsimp at hz ht;omega

end JointAreaLaws.Search
