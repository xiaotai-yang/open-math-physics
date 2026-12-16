import Gibbs.Hamiltonian.Prefactor

/-!
# Comparing the two real-time orbits

Both large Hamiltonians are compared with the very same open core. There
is never a locality assumption on the larger bath.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma two_sides (f : Op ι →⋆ₐ[ℂ] Op κ) {X A : Op ι} {B : Op κ} {q : ℝ}
    (p : ‖X - A‖ ≤ q) (r : ‖f X - B‖ ≤ q) : ‖f A - B‖ ≤ 2 * q := by
  have h : ‖f A - f X‖ ≤ q := by
    rw [norm_sub_rev, ← map_sub]
    exact (embed_norm f _).trans p
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f X) _).trans (add_le_add h r)

lemma sign_choice (t : ℝ) : ∃ b : ℝ, |b| ≤ 1 ∧ |t| * b = t := by
  rcases le_total 0 t with h|h
  · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,by simp,by simp [abs_of_nonpos h]⟩

theorem rotation_locality (d R : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Λ : Region d} {D : Interaction d} {H : Energy (Bits Λ)}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Energy κ}
      (x : Λ) (s : ℕ), HermitianOn Λ D → RangeOn Λ D R → Incident Λ D J →
      H.mat = total Λ D →
      Agrees (hood_sub : hood Λ {x.val} (s+R) ⊆ Λ) (total Λ D) f E.mat →
      ∀ (A : Op (Bits ({x.val} : Region d))) (t : ℝ),
        ‖f (H.rotate t (localOp (singleton_subset_iff.mpr x.property) A)) -
          E.rotate t (f (localOp (singleton_subset_iff.mpr x.property) A))‖ ≤
          K * exp (-(1/4)*s) * ‖A‖ * exp (hamSpeed d R J * |t|) := by
  obtain ⟨C,hC,p⟩ := one_side d
  obtain ⟨K,hK,k⟩ := cutoff_bound d R hJ hC
  refine ⟨K,hK,?_⟩
  intro Λ D H κ _ _ f E x s hd hr hj hm h A t
  let I := ({x.val} : Region d)
  let Q := hood Λ I (s+R)
  have u : Q ⊆ Λ := hood_sub
  have i : I ⊆ Q := sub_hood (singleton_subset_iff.mpr x.property)
  have e : I.Nonempty := singleton_nonempty _
  obtain ⟨b,hb,g⟩ := sign_choice t
  have z : Agrees u (total Λ D) (StarAlgHom.id ℂ _) H.mat := by
    rw [hm]
    exact Agrees.refl _ _
  have y := p hJ hd hr hj u z (Subset.refl Q) e i A hb (abs_nonneg t)
  have w := p hJ hd hr hj u h (Subset.refl Q) e i A hb (abs_nonneg t)
  simp only [id_embed, g] at y w
  apply (two_sides f y w).trans
  have m : 2 * cutoffCost J C Q I s ≤ K * exp (-(1/4)*s) := by
    apply (k Λ x.val s).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    rw [exp_le_exp, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) R]
  rw [← mul_assoc 2, ← mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (norm_nonneg A)) (exp_nonneg _)

end Gibbs
