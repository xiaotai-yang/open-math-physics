import Gibbs.Replica.Annular

/-! # An arbitrary change inside a clean layer has exponentially small influence -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

/-- Uniform in the two finite registers, both end Hamiltonians, and the
unchanged interaction between the copies beyond the clean band.
The observable may be a joint test of the entire opposite side. -/
theorem clean_layer (w : Bounds F R J) (a : Boundary F) (α : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ H ∈ F, ∀ {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b), CompactChange.Register g →
    CompactChange.Register b → ∀ {D E : Energy μ} {P : Region d}
    (p : P ⊆ H.sites) {s : ℕ}, R ≤ s → P.Nonempty → Small P (α*s) →
    Change H v p (hood_sub : hood H.sites P (15*s) ⊆ H.sites) D E →
    ∀ X : Op μ, (∀ Y, Commute X (see v (hood_sub : hood H.sites P (6*s) ⊆ H.sites) Y)) →
    X.IsHermitian → ‖X‖ ≤ 1 → ‖D.gibbs.mean X - E.gibbs.mean X‖ ≤ K*exp (-c*s) := by
  obtain ⟨K,c,x,y,k⟩ := band w a (α+2*9)
  obtain ⟨L,r,l,z,t⟩ := penalty_decay d R w.nonneg (α+2*6)
  refine ⟨K+L,min c r,by positivity,lt_min y z,?_⟩
  intro H m μ _ _ _ g b v r₁ r₂ D E P p s u h small e X off herm bound
  let I := hood H.sites P (6*s)
  let Q := hood H.sites P (9*s)
  have i : I ⊆ Q := hood_mono (by omega)
  have q : Q ⊆ H.sites := hood_sub
  have f := small_fatten (t:=9) small (sdiff_subset : Q\I ⊆ Q)
  have o : hood H.sites (Q\I) (6*s) ⊆ hood H.sites P (15*s) :=
    grow_hood (sdiff_subset : Q\I ⊆ Q) (by omega)
  have j := no_contact p ((sdiff_subset : Q\I ⊆ Q).trans q)
    (sdiff_disjoint : Disjoint (Q\I) I)
  have d₁ := k H m v r₁ r₂ ((sdiff_subset : Q\I ⊆ Q).trans q) u f (e.clean o j) (e.symm.clean o j)
  have n : I.Nonempty := h.mono (sub_hood p)
  have d₂ := t s I.card (small_card (small_fatten (t:=6) small (Subset.refl I)) n)
  have b₀ : hood H.sites I (R+s+R) ⊆ Q := double_hood (by omega)
  apply (annular w m e (sub_hood p) i (hood_mono (by omega)) n b₀ d₁ off herm bound).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (exp_weaken (min_le_left _ _) (Nat.cast_nonneg _)) x.le)
    (d₂.trans (mul_le_mul_of_nonneg_left (exp_weaken (min_le_right _ _) (Nat.cast_nonneg _)) l.le))

end Gibbs.Replica
