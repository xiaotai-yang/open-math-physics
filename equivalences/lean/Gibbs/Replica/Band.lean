import Gibbs.Replica.Agreement

/-! # A clean band has a uniform exponential test on both copies -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

theorem band (w : Bounds F R J) (a : Boundary F) (α : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ H ∈ F, ∀ {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b), CompactChange.Register g →
    CompactChange.Register b → ∀ {D E : Energy μ} {I : Region d}
    (i : I ⊆ H.sites) {s : ℕ}, R ≤ s → Small I (α*s) →
    Clean H v (hood_sub : hood H.sites I (6*s) ⊆ H.sites) D →
    Clean H v (hood_sub : hood H.sites I (6*s) ⊆ H.sites) E →
    Within (D.gibbs.onAlgebra (see v i)) (E.gibbs.onAlgebra (see v i)) (K*exp (-c*s)) := by
  obtain ⟨K,c,x,y,u⟩ := w.remote α
  obtain ⟨L,r,p,q,t⟩ := a (α+10)
  refine ⟨2*(6*L+K),min r c,by positivity,lt_min q y,?_⟩
  intro H f μ _ _ _ g b v z l D E I i s h j k m
  rcases I.eq_empty_or_nonempty with e|e
  · exact (CompactChange.empty_equal e).relax (by positivity)
  have A : Detached H i s (5*(L*exp (-r*s))+K*exp (-c*s)) :=
    u F (fun _ h => h) s h _ (by positivity) (t s) H f i e j (Subset.refl _) hood_sub
  have B := t s H f I i e (fun _ a _ b =>
    (j _ a _ b).mono (Nat.mul_le_mul_right _ (by omega)))
  apply (clean_distance A (by positivity) B z l k m).relax
  have R := mul_le_mul_of_nonneg_left (exp_weaken (min_le_left r c) (Nat.cast_nonneg s)) p.le
  have S := mul_le_mul_of_nonneg_left (exp_weaken (min_le_right r c) (Nat.cast_nonneg s)) x.le
  linarith only [R,S]

end Gibbs.Replica
