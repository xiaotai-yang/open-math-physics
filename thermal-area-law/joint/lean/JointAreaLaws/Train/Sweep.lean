import JointAreaLaws.Train.Cores

/-! A backward sweep with the chosen subspaces. No nesting assumption on the one-cut approximants is required. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d D : ℕ} [NeZero D] {Λ : Box 1 d} {M : Op Λ.Config} {δ : ℝ}

def Good (M : Op Λ.Config) (δ : ℝ) (i : ℕ) (U : Frame Λ i D) : Prop :=
  if hi : i = 0 then hi ▸ U = initial Λ D
  else if he : i = Λ.length then he ▸ U = final M D
  else i < Λ.length → IsFrame U ∧ matHsNorm (M-project U M) ≤ δ

theorem valid (h : Accessible Λ M D δ) (i : ℕ) : ∃ U : Frame Λ i D,Good M δ i U := by
  by_cases hi : i = 0
  · subst i;exact ⟨initial _ _,by simp [Good]⟩
  by_cases he : i = Λ.length
  · subst i;exact ⟨final M D,by simp [Good,hi]⟩
  by_cases hl : i < Λ.length
  · obtain ⟨U,hU,hu⟩ := frames h (Nat.pos_of_ne_zero hi) hl
    exact ⟨U,by rw [Good,dif_neg hi,dif_neg he];exact fun _ => ⟨hU,hu⟩⟩
  exact ⟨0,by simp [Good,hi,he,hl]⟩

theorem at_first {U : Atlas Λ D} (hu : ∀ i,Good M δ i (U i)) :
    U 0 = initial Λ D := by simpa [Good] using hu 0

theorem at_last {U : Atlas Λ D} (hu : ∀ i,Good M δ i (U i)) :
    U Λ.length = final M D := by
  have ht : Λ.length ≠ 0 := Nat.succ_ne_zero _
  simpa [Good,ht] using hu Λ.length

theorem inside {U : Atlas Λ D} (hu : ∀ i,Good M δ i (U i)) (hδ : 0 ≤ δ) (i : Fin Λ.length) :
    IsFrame (U i.val) ∧ matHsNorm (M-project (U i.val) M) ≤ δ := by
  by_cases hi : i.val = 0
  · rw [hi,at_first hu]
    constructor
    · rw [IsFrame,initial_id,one_mul]
    rw [← flat_error Λ 0,flat_project,initial_id,Matrix.mul_one,sub_self]
    simpa [matHsNorm,matHsNormSq_eq_sum] using hδ
  have h := hu i.val
  rw [Good,dif_neg hi,dif_neg i.isLt.ne] at h
  exact h i.isLt

theorem sweep {U : Atlas Λ D} (hu : ∀ i,Good M δ i (U i)) (hδ : 0 ≤ δ)
    (n : ℕ) (hn : n ≤ Λ.length) :
    matHsNorm (M - partialAt U n) ≤ ((Λ.length:ℝ)-n)*δ := by
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [partial_last (at_last hu),sub_self]
    simp [matHsNorm,matHsNormSq_eq_sum]
  | of_succ n hn ih =>
    let i : Fin Λ.length := ⟨n,hn⟩
    obtain ⟨hf,he⟩ := inside hu hδ i
    change matHsNorm (M-partialAt U i.val) ≤ _
    rw [partial_next]
    apply (projection_step hf _ _).trans
    apply (add_le_add he ih).trans_eq
    push_cast;ring

theorem simultaneous (h : Accessible Λ M D δ) (hδ : 0 ≤ δ) :
    ∃ T : Core Λ D,matHsNorm (M - eval T) ≤ Λ.length*δ := by
  choose U hu using valid h
  have he := sweep hu hδ 0 (Nat.zero_le _)
  rw [partial_zero (at_first hu),Nat.cast_zero,sub_zero] at he
  exact ⟨_,he⟩


end JointAreaLaws.Trains
