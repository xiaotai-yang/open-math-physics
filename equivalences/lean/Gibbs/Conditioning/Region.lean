import Gibbs.Conditioning.Ordinary

/-!
# Conditioning through a finite buffer

I is the test, Z contains its range neighborhood, and Q is the clean
buffer around Z. The arbitrary exterior interacts with the bath. The
new Hamiltonian agrees with the background on the full algebra of Z.
-/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs
variable {d R s : ℕ} {J : ℝ} {Λ I Z Q : Region d} {H : Interaction d}
  {κ : Type} [Fintype κ] [DecidableEq κ] {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}
  {D : Energy κ} {E : Op κ}

lemma brack_eq_of_commute {A B F : Op κ} (h : Commute (A-B) F) :
    brack A F = brack B F := by
  have u := h.eq
  rw [Matrix.sub_mul, Matrix.mul_sub] at u
  rw [brack_apply,brack_apply,sub_eq_iff_eq_add.mp u]
  abel

lemma brack_embed {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Op ι →⋆ₐ[ℂ] Op κ) (B A : Op ι) :
    brack (g B) (g A) = g (brack B A) := by
  simp only [brack_apply,map_sub,map_mul]

lemma Agrees.bracket {u : Z ⊆ Λ} (h : Agrees u (total Λ H) f D.mat)
    (r : RangeOn Λ H R) (b : hood Λ I R ⊆ Z)
    (i : I ⊆ Z) (A : Op (Bits I)) :
    brack D.mat (f (localOp (i.trans u) A)) =
      f (localOp u (brack (total Z H) (localOp i A))) := by
  have k := agrees_cut (s := 0) (I := I) r u (by rwa [zero_add])
  have q := k.restrict (sub_hood (i.trans u)) A
  simp only [id_embed] at q
  have e := h (localOp i A)
  rw [localOp_trans] at e
  rw [brack_eq_of_commute e,brack_embed,← brack_eq_of_commute q,← localOp_trans i u A,
    brack_embed]

def bufferError (d R : ℕ) (J C N s : ℝ) :=
  pairingError (C*J*N^2) (hamSpeed d R J) s * (2*(J*N)) +
    conditionError (C*J*N^2) (hamSpeed d R J) s

theorem conditioning_region (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ Q I Z : Region d} {H : Interaction d}
      {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {D : Energy κ} {E : Op κ}
      {J : ℝ} {R s : ℕ}, 0 ≤ J → HermitianOn Λ H → RangeOn Λ H R → Incident Λ H J →
      ∀ (u : Q ⊆ Λ), Agrees u (total Λ H) f D.mat → (∀ X, Commute E (f (localOp u X))) →
      E.PosSemidef → ‖E‖ ≤ 1 → hood Λ Z (s+R) ⊆ Q → hood Λ I R ⊆ Z →
      I.Nonempty → ∀ (i : I ⊆ Z) (z : Z ⊆ Q),
      ∃ T : Energy κ, Agrees (z.trans u) (total Λ H) f T.mat ∧
        ∀ A : Op (Bits I),
          let F := f (localOp (i.trans (z.trans u)) A)
          ‖D.gibbs.mean (F*E) - D.gibbs.mean E * T.gibbs.mean F‖ ≤
            bufferError d R J C Q.card s * ‖A‖ := by
  obtain ⟨C,hC,dist⟩ := distant_region d
  refine ⟨C,hC,?_⟩
  intro Λ Q I Z H κ _ _ _ f D E J R s hJ hH r j u w e he he1 b a n i z
  have p := dist hJ hH r j u w e he1 b (n.mono i) z
  have hk : 0 ≤ C * J * (Q.card:ℝ)^2 := by positivity
  obtain ⟨T,t,k⟩ := p.ordinary he he1 hk (hamSpeed_pos d R J).le (by positivity)
  have g := w.restrict z
  refine ⟨T,?_,?_⟩
  · intro X
    rw [← sub_add_sub_cancel T.mat D.mat]
    exact (t X).add_left (g X)
  intro A
  let F := f (localOp (i.trans (z.trans u)) A)
  let G := brack (total Z H) (localOp i A)
  have hc : Commute E F := by
    have x := e (localOp (i.trans z) A)
    rwa [localOp_trans] at x
  have g' : ‖G‖ ≤ 2*(J*Q.card)*‖A‖ := by
    have m : ‖total Z H‖ ≤ J*Q.card :=
      (j.restrict (z.trans u)).norm_total.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card z)) hJ)
    exact (commutator_cost _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left m zero_le_two)
      (localOp_norm i A) (norm_nonneg _) (by positivity))
  have l : ‖F‖ ≤ ‖A‖ := (embed_norm _ _).trans (localOp_norm _ _)
  refine (k F G hc (g.bracket r a i A)).trans ?_
  rw [bufferError,add_mul,mul_assoc (pairingError _ _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left g' (pairingError_nonneg hk _ _))
    (mul_le_mul_of_nonneg_left l (conditionError_nonneg hk _ _))

end Gibbs
