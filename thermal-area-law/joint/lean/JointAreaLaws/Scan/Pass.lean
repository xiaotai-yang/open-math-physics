import JointAreaLaws.Scan.Projection

/-! Column selection in one scan. Indifference between the two thresholds permits finite precision decisions. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire Kernel
variable {A J : Type} [Fintype A] [DecidableEq A]
    {c : J → A → ℂ} {δ : ℝ}

abbrev Log (J A : Type) := List (J × (A → ℂ))

def complement : Log J A → Op A
  | [] => 1
  | w :: L => complement L - proj w.2

def next (c : J → A → ℂ) (j : J) (L : Log J A) : Log J A :=
  (j,unitVec (complement L *ᵥ c j)) :: L

inductive Pass (c : J → A → ℂ) (δ : ℝ) : List J → Log J A → Prop
  | nil : Pass c δ [] []
  | skip {l L j} : Pass c δ l L → len (complement L *ᵥ c j) ≤ 2*δ → Pass c δ (j::l) L
  | take {l L j} : Pass c δ l L → δ ≤ len (complement L *ᵥ c j) → Pass c δ (j::l) (next c j L)

def scan (c : J → A → ℂ) (decide : Log J A → J → Bool) : List J → Log J A
  | [] => []
  | j::l =>
    let L := scan c decide l
    if decide L j then next c j L else L

theorem scan_pass (test : Log J A → J → Bool)
    (ht : ∀ L j,if test L j then δ ≤ len (complement L *ᵥ c j)
      else len (complement L *ᵥ c j) ≤ 2*δ) (l : List J) :
    Pass c δ l (scan c test l) := by
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    have hh := ht (scan c test l) j
    rw [scan]
    split <;> rename_i h
    · exact .take ih (by rwa [if_pos h] at hh)
    · exact .skip ih (by rwa [if_neg h] at hh)

theorem exact_pass (hd : 0 < δ) (c : J → A → ℂ) (l : List J) :
    Pass c δ l (scan c (fun L j => decide (δ ≤ len (complement L *ᵥ c j))) l) := by
  refine scan_pass _ ?_ _
  intro L j
  simp only [decide_eq_true_eq];split <;> linarith

structure Record (c : J → A → ℂ) (δ : ℝ) (L : Log J A) : Prop where
  good : Orthogonal (complement L)
  kills : ∀ p ∈ L, complement L *ᵥ c p.1 = 0
  unit : ∀ p ∈ L,len p.2 = 1
  strong : ∀ p ∈ L,δ ≤ ‖pair p.2 (c p.1)‖
  order : L.Pairwise fun p q => pair p.2 (c q.1) = 0

variable {l : List J} {L : Log J A}

theorem Record.append (h : Record c δ L) (hd : 0 < δ) {j : J}
    (hp : δ ≤ len (complement L *ᵥ c j)) : Record c δ (next c j L) := by
  obtain ⟨hu,hv,_⟩ := h.good.step (hd.trans_le hp)
  refine ⟨hu,?_,?_,?_,List.pairwise_cons.mpr ⟨?_,h.order⟩⟩
  · intro p he
    rcases List.mem_cons.mp he with rfl|he
    · exact hv
    rw [next,complement,h.good.cut,← mulVec_mulVec,h.kills _ he,mulVec_zero]
  · intro p he
    rcases List.mem_cons.mp he with rfl|he
    · exact unit_len (hd.trans_le hp)
    exact h.unit _ he
  · intro p he
    rcases List.mem_cons.mp he with rfl|he
    · dsimp only
      rw [h.good.pair_eq,unit_pair (hd.trans_le hp),Complex.norm_real,Real.norm_of_nonneg (len_nn _)]
      exact hp
    exact h.strong _ he
  · intro p he
    dsimp only
    rw [h.good.pair_eq,h.kills _ he,pair_zero]

theorem Pass.record (h : Pass c δ l L) (hd : 0 < δ) : Record c δ L := by
  induction h with
  | nil =>
    exact ⟨⟨by simp [complement],by simp [complement]⟩,by simp,by simp,by simp,by simp⟩
  | skip _ _ ih => exact ih
  | take _ hp ih => exact ih.append hd hp

theorem Pass.complete (h : Pass c δ l L) (hd : 0 < δ) :
    ∀ j ∈ l,len (complement L *ᵥ c j) ≤ 2*δ := by
  induction h with
  | nil => simp
  | skip _ hp ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hp
    exact ih _ hj
  | take h hp ih =>
    obtain ⟨_,hz,he⟩ := (h.record hd).good.step (hd.trans_le hp)
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [next,complement,hz,show len (0 : A → ℂ) = 0 by simp [len]];positivity
    exact (he _).trans (ih _ hj)


end JointAreaLaws.Scan
