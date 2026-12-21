import JointAreaLaws.Quarter
import JointAreaLaws.Mixed

/-!
Insertion of a local observable. A zero-edge cut requires no allowance
even for the fixed support cost. For a nontrivial cut we expand only the
probe, irrespective of the size of either region.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset Real
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem Cheap.right_factor {X : Op (ι × κ)} {p c : ℝ} (hp : 1 ≤ p) (h : Cheap p X c)
    (L : Op ι) (R : Op κ) (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1) :
    Cheap p (X * (L ⊗ₖ R)) c := by
  obtain ⟨_,⟨α,inst,P,Q,rfl,rfl⟩,he⟩ := h
  refine ⟨_,⟨α,inst,fun i => P i * L,fun i => Q i * R,?_,rfl⟩,?_⟩
  · simp only [Matrix.sum_mul,mul_kronecker_mul]
  apply le_trans _ he
  refine sum_le_sum fun i _ => ?_
  exact mul_le_mul ((schattenNorm_mul_opNorm_le hp _ _).trans
    (mul_le_of_le_one_right (schattenNorm_nonneg _ _) hl))
    ((schattenNorm_mul_opNorm_le hp _ _).trans (mul_le_of_le_one_right (schattenNorm_nonneg _ _) hr))
    (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)

namespace Box
variable {D d R k : ℕ} {Λ : Box D d} {b p c : ℝ} (A : Λ.Region)

theorem unit_cut {Z : Λ.Region} (a b : Λ.Basis Z) :
    Λ.across A (Λ.lift Z (Matrix.single a b 1)) = selector a b A ⊗ₖ selector a b Aᶜ := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  have he : (∀ x, compatible a b x (Λ.split A (i,j) x) (Λ.split A (i',j') x)) ↔
      (∀ x : ↥A, compatible a b x.val (i x) (i' x)) ∧
      (∀ x : ↥(Aᶜ : Λ.Region), compatible a b x.val (j x) (j' x)) := by
    constructor
    · intro h
      constructor
      · intro x
        have e := h x.val
        rwa [Λ.split_in _ _ _ x.property,Λ.split_in _ _ _ x.property] at e
      · intro x
        have e := h x.val
        rwa [Λ.split_out _ _ _ (mem_compl.mp x.property),
          Λ.split_out _ _ _ (mem_compl.mp x.property)] at e
    · rintro ⟨h,g⟩ x
      by_cases hx : x ∈ A
      · rw [Λ.split_in _ _ _ hx,Λ.split_in _ _ _ hx]
        exact h ⟨x,hx⟩
      · rw [Λ.split_out _ _ _ hx,Λ.split_out _ _ _ hx]
        exact g ⟨x,mem_compl.mpr hx⟩
  simp only [across,submatrix_apply,lift_unit,he,selector,kroneckerMap_apply,of_apply,
    mul_ite,mul_one,mul_zero]
  split_ifs <;> first | rfl | tauto

theorem noncrossing (ha : Λ.boundary A = 0) (Z : Λ.Region) :
    Z ⊆ A ∨ Z ⊆ Aᶜ := by
  by_contra! h
  obtain ⟨i,_,hi⟩ := not_subset.mp h.2
  obtain ⟨j,_,hj⟩ := not_subset.mp h.1
  obtain ⟨e,he,_⟩ := Λ.first_exit A i j (by simpa using hi) hj
  exact (card_pos.mpr (show (Λ.edges A).Nonempty from ⟨_,he⟩)).ne' ha

theorem insert_trivial {X : Op (Λ.Basis A × Λ.Basis Aᶜ)} {P : Op Λ.Config}
    (ha : Λ.boundary A = 0) (hp : 1 ≤ p) (h : Cheap p X c) (hP : Λ.Probe k P) :
    Cheap p (X * Λ.across A P) c := by
  obtain ⟨hn,Z,_,hs⟩ := hP
  rcases Λ.noncrossing A ha Z with hz|hz
  · obtain ⟨L,rfl⟩ := hs.mono hz
    rw [across,lift]
    simp only [submatrix_submatrix,Equiv.symm_comp_self,submatrix_id_id]
    exact h.right_factor hp L 1 ((alg_norm L).symm.trans_le hn) norm_one.le
  · obtain ⟨M,rfl⟩ := hs.mono hz
    have he : Λ.lift Aᶜ M = joined A 1 M := by rw [joined,map_one,one_mul];rfl
    rw [he,joined_eq,across]
    simp only [submatrix_submatrix,Equiv.symm_comp_self,submatrix_id_id]
    exact h.right_factor hp 1 M norm_one.le ((alg_norm M).symm.trans_le hn)

theorem insert_probe {X : Op (Λ.Basis A × Λ.Basis Aᶜ)} {P : Op Λ.Config}
    (hp : 1 ≤ p) (hc : 0 ≤ c) (h : Cheap p X c) (hP : Λ.Probe k P) :
    Cheap p (X * Λ.across A P) (exp ((d:ℝ)^(2*k)*Λ.boundary A)*c) := by
  by_cases ha : Λ.boundary A = 0
  · rw [ha,Nat.cast_zero,mul_zero,exp_zero,one_mul]
    exact Λ.insert_trivial A ha hp h hP
  obtain ⟨hn,Z,hk,hs⟩ := hP
  obtain ⟨L,hL,he⟩ := supported_expansion hs
  let F (j : Λ.Basis Z × Λ.Basis Z) := X * Λ.across A (Λ.lift Z (Matrix.single j.1 j.2 1))
  have e : X * Λ.across A P = ∑ j, L j.1 j.2 • F j := by
    rw [he]
    have e' : Λ.across A (∑ j : Λ.Basis Z × Λ.Basis Z, L j.1 j.2 •
        Λ.lift Z (Matrix.single j.1 j.2 1)) =
        ∑ j : Λ.Basis Z × Λ.Basis Z, L j.1 j.2 • Λ.across A (Λ.lift Z (Matrix.single j.1 j.2 1)) := by
      ext i j; simp [across,Matrix.sum_apply]
    rw [e',Matrix.mul_sum]
    simp only [Matrix.mul_smul,F]
  rw [e]
  apply Cheap.mono (a := ∑ _ : Λ.Basis Z × Λ.Basis Z,c)
  · apply Cheap.sum
    intro j _
    have hf : Cheap p (F j) c := by
      rw [show F j = X * Λ.across A _ from rfl,unit_cut]
      exact h.right_factor hp _ _ (selector_norm _ _ _) (selector_norm _ _ _)
    exact (hf.smul (zero_lt_one.trans_le hp) _).mono
      (mul_le_of_le_one_left hc ((hL _ _).trans hn))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  have he' := (Λ.basis_card Z).trans (Nat.pow_le_pow_right Λ.size_pos hk)
  have hc' : (Fintype.card (Λ.Basis Z × Λ.Basis Z) : ℝ) ≤ (d:ℝ)^(2*k) := by
    rw [Fintype.card_prod,two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul he' he'
  exact hc'.trans ((le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha : (1:ℝ) ≤ Λ.boundary A)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

end Box
end JointAreaLaws
