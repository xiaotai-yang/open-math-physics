import JointAreaLaws.Lower.Wiring

/-! The phase has a four-letter local presentation. The winding parameter
is recovered from a single marker and the occupation string. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv

inductive Letter where
  | active | passive | mark | tail
  deriving DecidableEq, Fintype
open Letter

def follows : Letter → Letter → Prop
  | active, b => b ≠ tail
  | passive, b => b = passive
  | mark, b => b = tail
  | tail, b => b = tail

instance (a b : Letter) : Decidable (follows a b) := by cases a <;> unfold follows <;> infer_instance

abbrev Line (m : ℕ) := Fin (2*m) → Letter
abbrev TapeState (m : ℕ) := Line m × Track m
abbrev Board (m n : ℕ) := Fin n → TapeState m
abbrev Raw (m n : ℕ) := Data m n × Board m n

variable {m n : ℕ}

def picture (p : Phase m) (x : Track m) : Line m := fun i =>
  match p with
  | .inl r => if i.val < r.val then active else passive
  | .inr q => if i.val < m+(marker x q).val then active
              else if i.val = m+(marker x q).val then mark else tail

def showTape (c : Clock m) : TapeState m := (picture c.1 c.2,c.2)

def board (x : World m n) : Board m n := fun e => showTape (x e)

def wordOK (v : Line m) : Prop :=
  (∀ i, i.val = 0 → v i ≠ tail) ∧
  (∀ i, v i = mark → m ≤ i.val) ∧
  (∀ i j, j.val = i.val+1 → follows (v i) (v j))

instance (v : Line m) : Decidable (wordOK v) := by unfold wordOK; infer_instance

theorem picture_arm {r : ℕ} (h : r ≤ 2*m) (x : Track m) (i : Fin (2*m)) :
    picture (arm r) x i = if i.val < r then active else passive := by
  change (if i.val < (index (2*m+1) r).val then active else passive) = _
  rw [index_val (Nat.lt_succ_of_le h)]

theorem picture_wind (q : Fin m) (x : Track m) (i : Fin (2*m)) :
    picture (wind q) x i = if i.val < m+(marker x q).val then active
      else if i.val = m+(marker x q).val then mark else tail := rfl

theorem picture_reach (p : Phase m) (x : Track m) (i : Fin (2*m)) :
    picture p x i ≠ passive ↔ i.val < reach p := by
  cases p with
  | inl r => by_cases h : i.val < r.val <;> simp [picture,reach,h]
  | inr q => simp only [reach]; simp only [picture];split_ifs <;> simp

theorem picture_OK (p : Phase m) (x : Track m) : wordOK (picture p x) := by
  cases p with
  | inl r =>
    refine ⟨fun i h => ?_,fun i h => ?_,fun i j h => ?_⟩
    · simp only [picture];split <;> simp
    · simp only [picture] at h; split at h <;> contradiction
    · simp only [picture]; split_ifs <;> first | decide | omega
  | inr q =>
    refine ⟨fun i h => ?_,fun i h => ?_,fun i j h => ?_⟩
    · simp only [picture]; split_ifs <;> first | decide | omega
    · simp only [picture] at h; split_ifs at h ; first | contradiction | omega
    · simp only [picture]; split_ifs <;> first | decide | omega

theorem letter_ray {v : Line m} (hv : wordOK v) (i : Fin (2*m)) (c : Letter)
    (hi : v i = c) (h : ∀ b, follows c b → b = c) (j : Fin (2*m)) (hj : i.val ≤ j.val) :
    v j = c := by
  obtain ⟨j,hj'⟩ := j
  change i.val ≤ j at hj
  induction j,hj using Nat.le_induction with
  | base => exact hi
  | succ j hj ih =>
    have h' := hv.2.2 ⟨j,by omega⟩ ⟨j+1,hj'⟩ rfl
    rw [ih] at h'
    exact h _ h'

theorem word_decode {v : Line m} (hv : wordOK v) (x : Track m) :
    ∃ p, picture p x = v := by
  by_cases ha : ∀ i, v i = active
  · exact ⟨arm (2*m),funext fun i => by rw [picture_arm le_rfl,if_pos i.isLt,ha]⟩
  let s := univ.filter fun i => v i ≠ active
  have hn : s.Nonempty := by
    push Not at ha; obtain ⟨i,hi⟩ := ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.min' hn
  have hi : v i ≠ active := (mem_filter.mp (min'_mem s hn)).2
  have left (j : Fin (2*m)) (h : j.val < i.val) : v j = active := by
    by_contra e
    exact (not_le.mpr h) (show i.val ≤ j.val from min'_le s j (mem_filter.mpr ⟨mem_univ _,e⟩))
  cases he : v i with
  | active => contradiction
  | passive =>
    refine ⟨arm i.val,funext fun j => ?_⟩
    rw [picture_arm i.isLt.le]
    split
    · exact (left _ (by assumption)).symm
    · exact (letter_ray hv i _ he (fun _ h => h) _ (by omega)).symm
  | tail =>
    have h0 : i.val ≠ 0 := fun h => hv.1 i h he
    let j : Fin (2*m) := ⟨i.val-1,by omega⟩
    have hj : j.val = i.val-1 := rfl
    have h' := hv.2.2 j i (by omega)
    rw [left j (by omega),he] at h'
    exact False.elim (h' rfl)
  | mark =>
    have hm := hv.2.1 i he
    let q : Fin m := (marker x).symm ⟨i.val-m,by omega⟩
    have hq : m+(marker x q).val = i.val := by
      unfold q;rw [apply_symm_apply];simp only;omega
    refine ⟨wind q,funext fun j => ?_⟩
    rw [picture_wind,hq]
    split
    · exact (left _ (by assumption)).symm
    split
    · rename_i h;rw [Fin.ext h,he]
    · let k : Fin (2*m) := ⟨i.val+1,by omega⟩
      have hk : k.val = i.val+1 := rfl
      have h' := hv.2.2 i k hk
      rw [he] at h'
      exact (letter_ray hv k tail h' (fun _ h => h) j (by omega)).symm

theorem picture_inj (x : Track m) : Function.Injective (fun p => picture p x) := by
  intro p q e
  change picture p x = picture q x at e
  have eq : reach p = reach q := by
    have he (i : Fin (2*m)) := (picture_reach p x i).symm.trans
      ((show picture p x i ≠ passive ↔ picture q x i ≠ passive by rw [e]).trans
        (picture_reach q x i))
    have hp := reach_le p
    have hq := reach_le q
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := he ⟨reach p,by omega⟩;simp only at this;omega
    · have := he ⟨reach q,by omega⟩;simp only at this;omega
  have hw (r : Fin m) (p : Phase m) (h : picture p x = picture (wind r) x) : p = wind r := by
    let i : Fin (2*m) := ⟨m+(marker x r).val,by omega⟩
    have ht := congrFun h i
    rw [picture_wind,show i.val = m+(marker x r).val from rfl,if_neg (lt_irrefl _),if_pos rfl] at ht
    cases p with
    | inl k => simp only [picture] at ht;split at ht <;> contradiction
    | inr j =>
      change picture (wind j) x i = mark at ht
      rw [picture_wind] at ht
      split_ifs at ht
      rename_i h₁ h₂
      have he : marker x j = marker x r := Fin.ext (by have : i.val = m+(marker x r).val := rfl; omega)
      rw [(marker x).injective he];rfl
  cases p with
  | inr r => exact (hw r _ e.symm).symm
  | inl a =>
    cases q with
    | inr r => exact hw r _ e
    | inl b => exact congrArg Sum.inl (Fin.ext eq)

theorem showTape_inj : Function.Injective (showTape (m := m)) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  have e : x = y := congrArg Prod.snd h
  subst y
  exact Prod.ext (picture_inj _ (congrArg Prod.fst h)) rfl

theorem board_inj : Function.Injective (board (m := m) (n := n)) :=
  fun _ _ h => funext fun i => showTape_inj (congrFun h i)

end JointAreaLaws.Lower.Tape
