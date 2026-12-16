import Gibbs.Recovery.Spin

/-! # Checking the two cuts on an actual column -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {τ : Type*} [Fintype τ] [DecidableEq τ]
namespace Spin
variable {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} (n : Spin τ j f)
  {t : ℝ} {X : Col μ α}

lemma cut_inner {K} (l : K ∈ (n.net α).cut.step) : K ∈ innerMoves α f := by
  obtain ⟨_,⟨H,h,rfl⟩,a,_,z,rfl⟩ := l
  have b (i) : ∃ Y : Op κ, Y.IsHermitian ∧ (a i:ℂ) • n.Q i = f Y := by
    by_cases hi : i ∈ n.far
    · exact ⟨0, Matrix.isHermitian_zero,by rw [z i hi];simp⟩
    obtain ⟨Y,y,q⟩ := n.contained i hi
    exact ⟨(a i:ℂ) • Y, y.smul (by simp [IsSelfAdjoint]),by rw [q,map_smul]⟩
  choose Z p q using b
  have hz : (∑ i, Z i).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_sum]
    exact sum_congr rfl (fun i _ => (p i).eq)
  refine ⟨j H + ∑ i, Z i,(embed_hermitian j h).add hz,?_⟩
  rw [n.mix,← motion_add,map_add, map_sum]
  simp only [q]
  rfl

lemma fixed {e : Op ι →⋆ₐ[ℂ] Op μ} {A : Moves (Col μ α)}
    (p : Path A (Inside α e) t X) (m : A.step ⊆ innerMoves α e)
    (u : ∀ J ∈ A.pulse, ∃ U, Normalizes U e ∧ J = turn α U) :
    X ∈ Inside α e := by
  induction p with
  | start h => exact h
  | step _ l _ ih =>
    obtain ⟨H,h,rfl⟩ := m l
    exact inside_motion ih h _
  | pulse _ l ih =>
    obtain ⟨U,⟨V,k,a⟩,rfl⟩ := u _ l
    exact inside_turn ih k a

lemma cut_result (p : Path (n.net α).cut (Inside α (f.comp j)) t X) :
    X ∈ Inside α f := by
  induction p with
  | start h => exact inside_embed h f j (fun _ => rfl)
  | step _ l _ ih =>
    obtain ⟨H,h,rfl⟩ := n.cut_inner l
    exact inside_motion ih h _
  | pulse _ l ih =>
    obtain ⟨i,rfl⟩ := l
    obtain ⟨V,k,a⟩ := n.normB i
    exact inside_turn ih k a

lemma data [Nonempty μ] (α : Type*) [Fintype α] :
    (n.net α).Data (Inside α (f.comp j)) (Inside α f) (Tests α f) := by
  refine ⟨?_,fun _ _ p => n.cut_result p,fun _ h _ p => test_read h p,?_,?_,?_⟩
  · intro t X p
    refine fixed p (fun _ h => h) ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,n.normA i,rfl⟩
  · rintro _ ⟨H,_,k,rfl⟩ _ ⟨Z,_,q⟩
    funext i
    rw [motion_apply,q,(k _).eq,sub_self,smul_zero,Pi.zero_apply]
  · rintro i hi _ ⟨Z,_,q⟩
    funext l
    change (turn α (n.Q i) _ l) = _
    rw [turn_apply,q]
    exact turn_trivial (n.unit i) (n.avoids i hi _)
  · exact fun _ _ b i x =>
      (n.unitary_moves α).charge b (n.unit i) (n.herm i) x

lemma control [Nonempty κ] (α : Type*) [Fintype α] :
    Controlled (n.net α).full (Inside α (f.comp j)) (Tests α f) :=
  (n.unitary_moves α).control _

end Spin
end Recovery
end Gibbs
