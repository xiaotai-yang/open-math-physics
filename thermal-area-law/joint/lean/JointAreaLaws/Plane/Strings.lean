import JointAreaLaws.Plane.Parity

/-! Jordan–Wigner signs on the interior spins. The final index has no
interior spin, so its flip is the identity. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Finset
abbrev Mid (m : ℕ) := Fin m → Bool
abbrev Lead (m : ℕ) := Ends (Mid m)

variable {m : ℕ}

def turn (i : Fin (m+1)) (x : Mid m) (j : Fin m) :=
  if j.val = i.val then !x j else x j

theorem turn_turn (i : Fin (m+1)) (x : Mid m) : turn i (turn i x) = x := by
  funext j
  simp only [turn]
  split <;> simp

theorem turn_comm (i j : Fin (m+1)) (x : Mid m) :
    turn i (turn j x) = turn j (turn i x) := by
  funext k
  simp only [turn]; split_ifs <;> rfl

@[simp] theorem turn_last (x : Mid m) : turn (Fin.last m) x = x := by
  funext j
  simp [turn,ne_of_lt j.isLt]

def parity (j : Fin (m+1)) (x : Mid m) :=
  ∏ k : Fin m with k.val < j.val, bitSign (x k)

def total (x : Mid m) := parity (Fin.last m) x

theorem parity_sq (i : Fin (m+1)) (x : Mid m) : parity i x * parity i x = 1 := by
  simp only [parity,← prod_mul_distrib,bitSign_sq,prod_const_one]

theorem total_sq (x : Mid m) : total x * total x = 1 := parity_sq _ _

@[simp] theorem parity_zero (x : Mid m) : parity 0 x = 1 := by simp [parity]

theorem parity_turn (i j : Fin (m+1)) (x : Mid m) :
    parity j (turn i x) = if i < j then -parity j x else parity j x := by
  let s := univ.filter fun k : Fin m => k.val < j.val
  by_cases h : i < j
  · rw [if_pos h]
    let k : Fin m := ⟨i.val,by omega⟩
    have hk : k ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
    have he : (∏ l ∈ s.erase k, bitSign (turn i x l)) = ∏ l ∈ s.erase k, bitSign (x l) := by
      refine prod_congr rfl fun l hl => ?_
      have hn : l.val ≠ i.val := fun e => (mem_erase.mp hl).1 (Fin.ext e)
      rw [turn,if_neg hn]
    unfold parity
    rw [← mul_prod_erase s _ hk,← mul_prod_erase s (fun l => bitSign (x l)) hk,he,
      turn,if_pos (show k.val = i.val from rfl),bitSign_not,neg_mul]
  rw [if_neg h]
  apply prod_congr rfl;intro k hk
  have := (mem_filter.mp hk).2
  rw [turn,if_neg (by omega)]

theorem total_turn {i : Fin (m+1)} (hi : i.val < m) (x : Mid m) :
    total (turn i x) = -total x := by
  rw [total,parity_turn,if_pos (show i < Fin.last m from hi)];rfl

theorem parity_next (j : Fin m) (x : Mid m) :
    parity j.succ x = bitSign (x j) * parity j.castSucc x := by
  have he : (univ.filter fun k : Fin m => k.val < j.succ.val) =
      insert j (univ.filter fun k : Fin m => k.val < j.castSucc.val) := by
    ext k;simp [Fin.ext_iff];omega
  rw [parity,he,prod_insert (by simp),parity]

def ending (j : Fin (m+1)) (c : Bool) :=
  if j = Fin.last m then bitSign c else 1

theorem ending_sq (j : Fin (m+1)) (c : Bool) : ending j c * ending j c = 1 := by
  unfold ending; split <;> simp

end JointAreaLaws.Plane
