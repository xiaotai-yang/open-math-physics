import Gibbs.Recovery.Twirl

/-! # A real product expansion with constants depending on support size -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {γ : Type*} [DecidableEq γ] {Λ X Y : Finset γ} {U V A B : Op (Bits Λ)}

structure Letter (X : Finset γ) (A : Op (Bits Λ)) : Prop where
  word : Word A
  herm : A.IsHermitian
  supp : Supported X A

lemma slot_letter (x : Λ) (a : Fin 4) : Letter {x.val} (slot x a) := by
  unfold slot
  split
  · exact ⟨.unit _ _, onsite_hermitian _ _, Supported.onsite x (mem_singleton_self _) _⟩
  · exact ⟨.id,Matrix.isHermitian_one,Supported.one _⟩

lemma attach {x : Λ} (hx : x.val ∉ X) (a : Fin 4) (k : Letter X A) :
    Letter (insert x.val X) (slot x a * A) := by
  have m := slot_letter x a
  have q := disjoint_supported (singleton_subset_iff.mpr x.property) m.supp k.supp
    (disjoint_singleton_left.mpr hx)
  exact ⟨m.word.mul k.word,by rw [Matrix.IsHermitian,conjTranspose_mul,m.herm.eq,k.herm.eq,q.eq],
    (m.supp.weaken (singleton_subset_iff.mpr (mem_insert_self _ _))).mul
      (k.supp.weaken (subset_insert _ _))⟩

lemma split_piece {x : Λ} (hx : x.val ∉ X) (a : Fin 4)
    (k : Supported (insert x.val X) A) :
    Supported X (twirl x (slot x a * A)) ∧ ‖twirl x (slot x a * A)‖ ≤ ‖A‖ := by
  have m := slot_letter x a
  have p := ((m.supp.weaken (singleton_subset_iff.mpr (mem_insert_self _ _))).mul k).twirl x
  rw [erase_insert hx] at p
  exact ⟨p,(twirl_norm x _).trans_eq (CStarRing.norm_mem_unitary_mul _ m.word.unitary)⟩

theorem split_complex (s : X ⊆ Λ) (p : Supported X A) :
    ∃ (P : Fin (4^X.card) → Op (Bits Λ)) (c : Fin (4^X.card) → ℂ),
      (∀ j, Letter X (P j)) ∧ (∀ j, ‖c j‖ ≤ ‖A‖) ∧ A = ∑ j, c j • P j := by
  induction X using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨z,h⟩ := p.scalar
    rw [card_empty,pow_zero]
    exact ⟨fun _ => 1,fun _ => z,fun _ => ⟨.id,Matrix.isHermitian_one, Supported.one _⟩,
      fun _ => by rw [h,norm_smul,norm_one,mul_one],by simpa using h⟩
  | @insert i X hi ih =>
    let x : Λ := ⟨i,s (mem_insert_self _ _)⟩
    let B := fun j => twirl x (slot x j * A)
    have b (j) : Supported X (B j) ∧ ‖B j‖ ≤ ‖A‖ := split_piece (x := x) hi j p
    choose Q a g r u using fun j => ih ((subset_insert _ _).trans s) (b j).1
    rw [card_insert_of_notMem hi,pow_succ']
    let e : Fin 4 × Fin (4^X.card) ≃ Fin (4 * 4^X.card) := finProdFinEquiv
    refine ⟨fun j => slot x (e.symm j).1 * Q (e.symm j).1 (e.symm j).2,
      fun j => a (e.symm j).1 (e.symm j).2, fun _ => attach (x := x) hi _ (g _ _),
      fun _ => (r _ _).trans (b _).2,?_⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    apply Eq.trans (slots x A).symm
    refine sum_congr rfl fun j _ => ?_
    change slot x j * B j = _
    rw [u,Finset.mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Matrix.mul_smul,Equiv.symm_apply_apply]

theorem pauli_expansion (s : X ⊆ Λ) (p : Supported X A) (h : A.IsHermitian) :
    ∃ (P : Fin (4^X.card) → Op (Bits Λ)) (c : Fin (4^X.card) → ℝ),
      (∀ j, Letter X (P j)) ∧ (∀ j, |c j| ≤ ‖A‖) ∧ A = ∑ j, (c j:ℂ) • P j := by
  obtain ⟨P,c,u,v,e⟩ := split_complex s p
  refine ⟨P,fun i => (c i).re,u,fun i => (Complex.abs_re_le_norm _).trans (v _),?_⟩
  calc
    A = (2:ℂ)⁻¹ • (A+Aᴴ) := by
      rw [h.eq,← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    _ = _ := by
      rw [e,conjTranspose_sum,← sum_add_distrib,smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [conjTranspose_smul,(u i).herm.eq,← add_smul,Complex.star_def,Complex.add_conj,
        smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]

end Gibbs.Recovery
