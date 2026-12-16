import Gibbs.Conditioning.Estimate
import Gibbs.Hamiltonian.Locality

/-!
# A remote observable in the presence of an unrestricted exterior
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The algebra on which a real-time commutator is small is specified
by the unital star homomorphism f. -/
def Distant (D : Energy κ) (E : Op κ) (f : Op ι →⋆ₐ[ℂ] Op κ) (K v s : ℝ) :=
  ∀ (F : Op ι) (t : ℝ), ‖E * D.rotate t (f F) - D.rotate t (f F) * E‖ ≤
    K * ‖F‖ * exp (-(1/2)*s) * exp (v*|t|)

lemma comm_near {E T Z : Op κ} (h : Commute E Z) (e : ‖E‖ ≤ 1) :
    ‖E*T-T*E‖ ≤ 2*‖Z-T‖ := by
  have a := commutator_cost E (T-Z)
  rw [Matrix.mul_sub,Matrix.sub_mul,h.eq,sub_sub_sub_cancel_right] at a
  rw [norm_sub_rev Z]
  exact a.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem distant_region (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ Q I : Region d} {H : Interaction d}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}
      {D : Energy κ} {E : Op κ} {J : ℝ} {R s : ℕ}, 0 ≤ J → HermitianOn Λ H →
      RangeOn Λ H R → Incident Λ H J → ∀ (u : Q ⊆ Λ), Agrees u (total Λ H) f D.mat →
      (∀ X, Commute E (f (localOp u X))) → ‖E‖ ≤ 1 → hood Λ I (s+R) ⊆ Q →
      I.Nonempty → ∀ i : I ⊆ Q,
        Distant D E (f.comp (localOp (i.trans u))) (C * J * Q.card^2) (hamSpeed d R J) s := by
  obtain ⟨C,hC,k⟩ := one_side d
  refine ⟨32*C,by positivity,?_⟩
  intro Λ Q I H κ _ _ f D E J R s hJ hd hr hj u h g he v n i F t
  obtain ⟨b,hb,r⟩ := sign_choice t
  have p := k hJ hd hr hj u h v n i F hb (abs_nonneg t)
  rw [r] at p
  apply (comm_near (g _) he).trans
  refine (mul_le_mul_of_nonneg_left p zero_le_two).trans ?_
  unfold cutoffCost
  have l : (I.card:ℝ) ≤ Q.card := Nat.cast_le.mpr (card_le_card i)
  calc
    _ = 32*C * J * (Q.card*I.card:ℝ) * ‖F‖ * exp (-(1/2)*(s:ℝ)) *
          exp (hamSpeed d R J*|t|) := by ring
    _ ≤ _ := by rw [sq]; gcongr

end Gibbs
