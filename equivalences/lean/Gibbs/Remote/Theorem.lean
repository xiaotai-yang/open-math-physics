import Gibbs.Remote.Cost
import Gibbs.Contraction.Amplification

/-! # Joint decoupling from a single spatial test or an exponential hypothesis -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma full_gap {U : Region d} (u : U ⊆ Λ) (I : Region d) (s : ℕ) :
    Apart s I (U \ hood Λ I s) := by
  intro x h y k a
  exact (mem_sdiff.mp k).2 (mem_hood.mpr ⟨u (mem_sdiff.mp k).1,x,h,a⟩)

end Remote
open Remote
variable {d R : ℕ} {J : ℝ} {F : Family d}

/-- In the collar between 4s and 6s the bath terms can be arbitrary
beyond the outer edge. The error is independent of the number of
qubits or of the dimension beyond that edge. -/
theorem Bounds.remote (b : Bounds F R J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → BoundaryAt G (a+10) s δ →
    ∀ H ∈ G, ∀ {I S : Region d} (i : I ⊆ H.sites), I.Nonempty → Small I (a*s) →
      hood H.sites I (6*s) ⊆ S → S ⊆ H.sites →
      ∀ E : Exterior H.sites S, DistantProduct H E i (hood H.sites I (4*s))
        (5*δ + K*exp (-c*s)) := by
  obtain ⟨K,c,p,t,w⟩ := recovery_decay d R b.nonneg (a+8)
  refine ⟨2*K,c,by positivity,t,?_⟩
  intro G sub s h δ x k H v I S i e y m z E
  let M := hood H.sites I (4*s)
  let Q := hood H.sites I (5*s)
  let U := I ∪ (Q \ M)
  have q : Q ⊆ S := Subset.trans (hood_mono (by omega : 5*s ≤ 6*s)) m
  have u : U ⊆ Q := union_subset (sub_hood i) sdiff_subset
  have l : hood H.sites U s ⊆ S :=
    Subset.trans (grow_hood u (by omega : 5*s+s ≤ 6*s)) m
  have r : hood H.sites M s ⊆ Q := double_hood (by omega)
  have g : Small U ((a+10)*s) := small_fatten (t := 5) y u
  have p₁ : M.Nonempty := e.mono (sub_hood i)
  have p₂ : Small M ((a+8)*s) := small_fatten (t := 4) y (Subset.refl M)
  have a₁ := k H v U (u.trans (q.trans z)) e.inl g
  have b₁ := through_shell b (sub v) (sub_hood i) (hood_mono (by omega : 4*s ≤ 5*s))
    q z p₁ r (full_gap (q.trans z) I (4*s)) (by omega) l a₁ x E
  have b₂ := w s s le_rfl M.card (small_card p₂ p₁) _
    (cut_budget (I := M) hood_sub (b.incident H (sub v)))
  exact b₁.relax (add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b₂ zero_le_two))

end Gibbs
