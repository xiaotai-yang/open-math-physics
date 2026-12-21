import JointAreaLaws.Code.Radix

/-! Stable key ordering. Filtering a sorted output at a fixed key preserves the original order even when many values share the same key. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {A : Type} {L : List A} {F : A → ℕ} {m : ℕ}

def fiber (F : A → ℕ) (L : List A) (j : ℕ) := L.filter fun a => decide (F a = j)

theorem stable (F : A → ℕ) (L : List A) (k j : ℕ) :
    fiber F (radix F L k) j = fiber F L j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let R := radix F L k
    let p a := low k (F a)
    rw [radix,← ih]
    change fiber F (R.filter p ++ R.filter (fun a => !p a)) j = fiber F R j
    unfold fiber
    rw [List.filter_append,List.filter_filter,List.filter_filter]
    by_cases he : low k j = true
    · have h₁ : (fun a => (decide (F a = j) && p a)) = (fun a => decide (F a = j)) := by
        funext a;by_cases hh : F a = j <;> simp [p,hh,he]
      have h₂ : (fun a => (decide (F a = j) && !p a)) = (fun _ => false) := by
        funext a;by_cases hh : F a = j <;> simp [p,hh,he]
      simp [h₁,h₂]
    have h₁ : (fun a => (decide (F a = j) && !p a)) = (fun a => decide (F a = j)) := by
      funext a;by_cases hh : F a = j <;> simp [p,hh,he]
    have h₂ : (fun a => (decide (F a = j) && p a)) = (fun _ => false) := by
      funext a;by_cases hh : F a = j <;> simp [p,hh,he]
    simp [h₁,h₂]

theorem split_last (hs : L.Pairwise (fun a b => F a ≤ F b)) (hb : ∀ a ∈ L,F a < m+1) :
    L = (L.filter fun a => decide (F a < m)) ++ fiber F L m := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hs
    have hu := hb a (by simp)
    by_cases he : F a < m
    · rw [fiber,List.filter_cons,List.filter_cons,if_pos (decide_eq_true he),
        if_neg (by simp [he.ne]),List.cons_append]
      exact congrArg (a :: ·) (ih hl (fun b h => hb b (by simp [h])))
    have h₁ : ∀ b ∈ a::L,F b = m := by
      intro b hb'
      have hv := hb b hb'
      rcases List.mem_cons.mp hb' with rfl|h
      · omega
      have := ha b h;omega
    rw [fiber,List.filter_eq_nil_iff.mpr (by
      intro b hh;simp [h₁ _ hh]),List.nil_append,List.filter_eq_self.mpr (by
      intro b hh;simp [h₁ _ hh])]

theorem partition_keys (hs : L.Pairwise (fun a b => F a ≤ F b)) (hb : ∀ a ∈ L,F a < m) :
    L = (List.range m).flatMap (fiber F L) := by
  induction m generalizing L with
  | zero =>
    have hl : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => Nat.not_lt_zero _ (hb a ha)
    rw [hl];rfl
  | succ m ih =>
    let R := L.filter fun a => decide (F a < m)
    have ht : R = (List.range m).flatMap (fiber F R) :=
      ih (hs.filter _) fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine (split_last hs hb).trans (congrArg (· ++ _) (ht.trans ?_))
    apply List.flatMap_congr
    intro j hj
    have he := List.mem_range.mp hj
    unfold fiber R;rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases ha : F a = j <;> simp [ha,he]

theorem radix_eq {k : ℕ} (hb : ∀ a ∈ L,F a < m) (hm : m ≤ 2^k) :
    radix F L k = (List.range m).flatMap (fiber F L) := by
  rw [partition_keys (radix_sorted F L k fun a ha => (hb _ ha).trans_le hm)
    (m := m) (fun a ha => hb _ ((radix_perm _ _ _).mem_iff.mp ha))]
  exact List.flatMap_congr (fun _ _ => stable ..)


end JointAreaLaws.Code
