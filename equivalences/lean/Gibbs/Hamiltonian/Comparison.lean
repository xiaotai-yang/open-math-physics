import Gibbs.Hamiltonian.Speed
import Gibbs.Hamiltonian.Buffer

/-!
# Comparison with a common open core

The only error in the generator is the commutator with the crossing
interaction. It kills the truncated observable on the inner buffer.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rotation_comparison (f : Op ι →⋆ₐ[ℂ] Op κ) (P : Op ι) (L : Generator ι)
    (E : Energy κ) (b : ℝ) {C v : ℝ} (hC : 0 ≤ C)
    (p : ∀ u : ℝ, 0 ≤ u →
      ‖defect L (ham b E.mat) (embedding f) (flow L u P)‖ ≤ C * exp (v*u))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖f (flow L t P) - flow (ham b E.mat) t (f P)‖ ≤ C * exp ((max v 0 + 1) * t) := by
  let w := max v 0 + 1
  have hw : 1 ≤ w := le_add_of_nonneg_left (le_max_right _ _)
  apply (@duhamel_bound (Op ι) (Op κ) _ _ _ _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _)
    L (ham b E.mat) (embedding f) P t ht _ _ (exp_barrier C w) ?_).trans
  · exact sub_le_self _ (mul_nonneg hC (exp_nonneg _))
  · intro u hu
    apply (E.flow_norm b _ _).trans
    apply (p u hu.1).trans
    apply mul_le_mul_of_nonneg_left _ hC
    have vu := mul_le_mul_of_nonneg_right (show v ≤ w by unfold w; linarith [le_max_left v 0]) hu.1
    exact (exp_le_exp.mpr vu).trans (le_mul_of_one_le_right (exp_nonneg _) hw)

variable {d R s : ℕ} {Λ Q I : Region d} {D : Interaction d} {J b : ℝ}
  {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Energy κ}

lemma bridge_defect (u : Q ⊆ Λ) (p : Agrees u (total Λ D) f E.mat)
    (b : ℝ) (A : Op (Bits Q)) :
    defect (ham b (total Q D)) (ham b E.mat) (embedding (f.comp (localOp u))) A =
      -f (ham b (bridge Λ Q D) (localOp u A)) := by
  rw [defect, embedding_apply, embedding_apply, StarAlgHom.comp_apply, StarAlgHom.comp_apply,
    p.ham, ham_cut, map_add]
  abel

lemma Away.mono {K : Region d} {U : Op (Bits Λ)} (a : Away I U) (i : I ⊆ Λ) (k : K ⊆ I) :
    Away K U := by
  intro _ A
  have p := a i (localOp k A)
  rw [localOp_trans] at p
  exact p

lemma embedded_difference_bound (g : Op ι →⋆ₐ[ℂ] Op κ) (L : Generator κ)
    {C : ℝ} (h : ‖L‖ ≤ C) (A B : Op ι) (e : L (g B) = 0) :
    ‖L (g A)‖ ≤ C * ‖A-B‖ := by
  have p := L.le_opNorm (g (A-B))
  rw [map_sub, map_sub, e, sub_zero, ← map_sub] at p
  exact p.trans (mul_le_mul h (embed_norm g (A-B)) (norm_nonneg _) ((norm_nonneg L).trans h))

lemma bridge_defect_bound (u : Q ⊆ Λ) (p : Agrees u (total Λ D) f E.mat)
    (hb : |b| ≤ 1) (hr : RangeOn Λ D R) (hj : Incident Λ D J)
    (v : hood Λ I (s+R) ⊆ Q) (A : Op (Bits Q)) (O : Op (Bits (hood Q I s))) :
    ‖defect (ham b (total Q D)) (ham b E.mat) (embedding (f.comp (localOp u))) A‖ ≤
      2 * (J * Q.card) * ‖A - localOp hood_sub O‖ := by
  have k : hood Q I s ⊆ hood Λ I s := by
    intro x hx
    obtain ⟨h,q⟩ := mem_hood.mp hx
    exact mem_hood.mpr ⟨u h,q⟩
  have a := (bridge_away hr v).mono hood_sub k
  have e : ham b (bridge Λ Q D) (localOp u (localOp hood_sub O)) = 0 := by
    rw [localOp_trans]
    exact ham_commute b (a ((hood_sub : hood Q I s ⊆ Q).trans u) O).symm
  rw [bridge_defect u p, norm_neg]
  have q := (ham_bound hb (bridge Λ Q D)).trans (mul_le_mul_of_nonneg_left
    (bridge_norm u hj) (show (0:ℝ) ≤ 2 by norm_num))
  exact (embed_norm f _).trans (embedded_difference_bound (localOp u) (ham b (bridge Λ Q D))
    q A (localOp hood_sub O) e)

def hamSpeed (d R : ℕ) (J : ℝ) := max (4 * hamCost d R J) 0 + 1

lemma hamSpeed_pos (d R : ℕ) (J : ℝ) : 0 < hamSpeed d R J :=
  add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one

def cutoffCost (J C : ℝ) (Q I : Region d) (s : ℕ) :=
  2 * (J * Q.card) * (C * I.card * exp (-(1/2)*s)) * 8

theorem one_side (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ Q I : Region d} {D : Interaction d}
      {κ : Type} [Fintype κ] [DecidableEq κ] {f : Op (Bits Λ) →⋆ₐ[ℂ] Op κ} {E : Energy κ}
      {J b t : ℝ} {R s : ℕ}, 0 ≤ J → HermitianOn Λ D → RangeOn Λ D R → Incident Λ D J →
      ∀ (u : Q ⊆ Λ), Agrees u (total Λ D) f E.mat → hood Λ I (s+R) ⊆ Q →
      I.Nonempty → ∀ (i : I ⊆ Q) (A : Op (Bits I)), |b| ≤ 1 → 0 ≤ t →
      ‖f (localOp u (flow (ham b (total Q D)) t (localOp i A))) -
        E.rotate (t*b) (f (localOp (i.trans u) A))‖ ≤
        cutoffCost J C Q I s * ‖A‖ * exp (hamSpeed d R J * t) := by
  obtain ⟨C,hC,k⟩ := localized_tail d zero_lt_one
  refine ⟨C,hC,?_⟩
  intro Λ Q I D κ _ _ f E J b t R s hJ hd hr hj u p v hI i A hb ht
  rw [← localOp_trans i u, ← Energy.flow_eq_rotate]
  apply rotation_comparison (f.comp (localOp u)) (localOp i A) (ham b (total Q D)) E b
    (v := 4 * hamCost d R J) (by unfold cutoffCost; positivity) _ ht
  intro y hy
  have q := ham_propagate (hr.restrict u) (hj.restrict u) hJ (hd.restrict u) hb hI i A hy
  obtain ⟨O,hO⟩ := k hI (by positivity) q s
  apply (bridge_defect_bound u p hb hr hj v _ O).trans
  apply (mul_le_mul_of_nonneg_left hO (by positivity : 0 ≤ 2 * (J * Q.card))).trans
  exact le_of_eq (by unfold cutoffCost; ring)

end Gibbs
