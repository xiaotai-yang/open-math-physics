import JointAreaLaws.Lower.Sector

/-! Configurations of the overlapping tapes. Since activation is from
the left, the single exclusion test at each seam leaves exactly three
possibilities for the set of states of a tape when all others are fixed. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv

abbrev World (m n : ℕ) := Fin n → Clock m

variable {m n : ℕ} (x : World m n)

def Legal := ∀ i j : Fin n, j.val = i.val + 1 →
  reach (x i).1 ≤ m ∨ reach (x j).1 = 0

instance legalDec : Decidable (Legal x) := by unfold Legal; infer_instance

def legal (m n : ℕ) := univ.filter (@Legal m n)

theorem legal_iff : x ∈ legal m n ↔ Legal x := by simp [legal]

def cleared (i : Fin n) := Function.update x i idle
def frames (m : ℕ) (i : Fin n) := (legal m n).filter fun x => x i = idle

def openL (i : Fin n) : Prop := ∀ j : Fin n, i.val = j.val + 1 → reach (x j).1 ≤ m
def openR (i : Fin n) : Prop := ∀ j : Fin n, j.val = i.val + 1 → reach (x j).1 = 0

instance (i : Fin n) : Decidable (openL x i) := by unfold openL; infer_instance
instance (i : Fin n) : Decidable (openR x i) := by unfold openR; infer_instance

def access (i : Fin n) : Access :=
  if openL x i then if openR x i then .full else .half else .closed

theorem access_iff (i : Fin n) (c : Clock m) :
    (access x i).permits c ↔
    (openL x i ∨ reach c.1 = 0) ∧ (reach c.1 ≤ m ∨ openR x i) := by
  have := reach_le c.1
  unfold access Access.permits
  by_cases hl : openL x i <;> by_cases hr : openR x i <;> simp [hl,hr,Access.cap] <;> omega

variable {x}

theorem Legal.update (hx : Legal x) (i : Fin n) (c : Clock m) :
    Legal (Function.update x i c) ↔ (access x i).permits c := by
  rw [access_iff]
  constructor
  · intro h
    constructor
    · by_cases he : reach c.1 = 0
      · exact Or.inr he
      left
      intro j hj
      have ht := h j i hj
      rw [Function.update_self,Function.update_of_ne (by omega : j ≠ i)] at ht
      exact ht.resolve_right he
    · by_cases he : reach c.1 ≤ m
      · exact Or.inl he
      right
      intro j hj
      have ht := h i j hj
      rw [Function.update_self,Function.update_of_ne (by omega : j ≠ i)] at ht
      exact ht.resolve_left he
  · rintro ⟨hl,hr⟩ a b h
    by_cases e : a = i
    · subst a
      rw [Function.update_self,Function.update_of_ne (by omega : b ≠ i)]
      exact hr.imp_right fun k => k b h
    rw [Function.update_of_ne e]
    by_cases e' : b = i
    · subst b
      rw [Function.update_self]
      exact hl.imp_left fun k => k a h
    rw [Function.update_of_ne e']
    exact hx a b h

theorem Legal.clear (hx : Legal x) (i : Fin n) : Legal (cleared x i) :=
  (hx.update _ _).mpr (show reach (idle (m := m)).1 ≤ _ from by rw [reach_idle]; omega)

theorem Legal.frame (hx : Legal x) (i : Fin n) : cleared x i ∈ frames m i :=
  mem_filter.mpr ⟨(legal_iff _).mpr (hx.clear i), Function.update_self _ _ _⟩

theorem access_eq (x : World m n) (i : Fin n) (c : Clock m) :
    access (Function.update x i c) i = access x i := by
  have hl : openL (Function.update x i c) i ↔ openL x i := by
    exact forall_congr' fun j => forall_congr' fun h =>
      by rw [Function.update_of_ne (by omega : j ≠ i)]
  have hr : openR (Function.update x i c) i ↔ openR x i := by
    exact forall_congr' fun j => forall_congr' fun h =>
      by rw [Function.update_of_ne (by omega : j ≠ i)]
  simp only [access,hl,hr]

variable [NeZero m]

def wt (x : World m n) := ∏ i,weight (x i)
def outside (x : World m n) (i : Fin n) := ∏ j ∈ univ.erase i, weight (x j)

theorem wt_pos (x : World m n) : 0 < wt x := prod_pos fun _ _ => weight_pos _
theorem outside_pos (x : World m n) (i : Fin n) : 0 < outside x i := prod_pos fun _ _ => weight_pos _

omit [NeZero m] in
theorem wt_update (x : World m n) (i : Fin n) (c : Clock m) :
    wt (Function.update x i c) = outside x i * weight c := by
  rw [wt,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

omit [NeZero m] in
theorem split_world (i : Fin n) (f : World m n → ℝ) :
    ∑ x ∈ legal m n, wt x * f x =
      ∑ y ∈ frames m i, outside y i * ∑ c ∈ sector (access y i) m,
        weight c * f (Function.update y i c) := by
  simp only [Finset.mul_sum]
  rw [sum_sigma']
  symm
  let φ (p : Σ _ : World m n,Clock m) := Function.update p.1 i p.2
  let ψ (x : World m n) : Σ _ : World m n,Clock m := ⟨cleared x i,x i⟩
  refine sum_bij' (fun p _ => φ p) (fun x _ => ψ x) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hy,hc⟩ := mem_sigma.mp hp
    have h := (legal_iff _).mp (mem_filter.mp hy).1
    exact (legal_iff _).mpr ((h.update i _).mpr (mem_filter.mp hc).2)
  · intro x hx
    have h := (legal_iff _).mp hx
    refine mem_sigma.mpr ⟨h.frame i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ((h.clear i).update _ _).mp (by simpa [cleared,ψ] using h)
  · rintro ⟨y,c⟩ hp
    have h := (mem_filter.mp (mem_sigma.mp hp).1).2
    simp [ψ,φ,cleared,← h]
  · intro x hx
    simp [φ,ψ,cleared]
  · intro p hp
    simp only [φ,wt_update,mul_assoc]

end JointAreaLaws.Lower.Tape
