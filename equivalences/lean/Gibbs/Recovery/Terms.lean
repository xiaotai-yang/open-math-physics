import Gibbs.Recovery.Frame
import Gibbs.Geometry.Interactions
import Gibbs.Geometry.Decay

/-! # Expanding a list of bounded-range interactions -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}

abbrev Label (S : Finset (Region d)) :=
  (X : S) × Fin (4 ^ X.val.card)

def backing (i : Label S) := i.1.val

structure Expansion (Λ : Region d) (H : Interaction d) (S : Finset (Region d)) (R : ℕ) where
  P : Label S → Op (Bits Λ)
  a : Label S → ℝ
  valid : S ⊆ supports Λ
  small : ∀ X ∈ S, Small X R
  good : ∀ i, Letter (backing i) (P i)
  bounded : ∀ i, |a i| ≤ ‖H (backing i)‖
  value : (∑ X ∈ S, term Λ H X) = ∑ i, (a i:ℂ) • P i

theorem expand (h : HermitianOn Λ H) (s : S ⊆ supports Λ) (r : ∀ X ∈ S, Small X R) :
    Nonempty (Expansion Λ H S R) := by
  have g (X : S) := (mem_supports.mp (s X.property)).2
  choose P a k b e using fun X : S =>
    pauli_expansion (g X) (Supported.of_local (g X) (H X)) (embed_hermitian _ (h _ (s X.property)))
  refine ⟨⟨fun i => P i.1 i.2, fun i => a i.1 i.2, s,r, fun i => k _ _,
    fun i => (b _ _).trans (localOp_norm _ _),?_⟩⟩
  rw [Fintype.sum_sigma,← sum_finset_coe]
  refine sum_congr rfl fun Y _ => ?_
  rw [term_eq (g Y)]
  exact e Y

def piecesPerTerm (d R : ℕ) : ℝ := 4 ^ ((2*R+1)^d)

lemma pieces_pos (d R : ℕ) : 0 < piecesPerTerm d R := by unfold piecesPerTerm;positivity

namespace Expansion
variable (p : Expansion Λ H S R)
include p

lemma contained (i : Label S) : backing i ⊆ Λ := (mem_supports.mp (p.valid i.1.property)).2
lemma nonempty (i : Label S) : (backing i).Nonempty :=
  (mem_supports.mp (p.valid i.1.property)).1
lemma size (i : Label S) : Small (backing i) R := p.small _ i.1.property

lemma mass_bound (U : Finset (Label S)) (m : ∀ i ∈ U, ¬Disjoint (backing i) X) :
    (∑ i ∈ U, ‖H (backing i)‖) ≤
      piecesPerTerm d R * ∑ Z ∈ S.filter (fun Z => ¬Disjoint Z X), ‖H Z‖ := by
  classical
  let a := fun Z => if ¬Disjoint Z X then ‖H Z‖ else 0
  have n (Z) : 0 ≤ a Z := by unfold a; split <;> simp
  have c (Z : S) : ((4 ^ Z.val.card : ℕ) : ℝ) ≤ piecesPerTerm d R := by
    rw [piecesPerTerm,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num)
      (small_card (p.small _ Z.property) (mem_supports.mp (p.valid Z.property)).1)
  calc
    _ = ∑ i ∈ U, a (backing i) := sum_congr rfl fun i hi => (if_pos (m i hi)).symm
    _ ≤ ∑ i : Label S, a (backing i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => n _)
    _ = ∑ Z : S, ((4 ^ Z.val.card : ℕ) : ℝ) * a Z.val := by
      rw [Fintype.sum_sigma]
      simp only [backing, sum_const, card_univ,Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ Z : S, piecesPerTerm d R * a Z.val :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (c i) (n _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_filter]
      exact mul_le_mul_of_nonneg_left (sum_finset_coe a S).le (pieces_pos d R).le

lemma budget (h : Incident Λ H J) (y : X ⊆ Λ) (U : Finset (Label S))
    (m : ∀ i ∈ U, ¬Disjoint (backing i) X) :
    (∑ i ∈ U, ‖H (backing i)‖) ≤ piecesPerTerm d R * J * X.card := by
  rw [mul_assoc]
  exact (p.mass_bound U m).trans (mul_le_mul_of_nonneg_left
    (h.budget y _ ((filter_subset _ _).trans p.valid) (fun _ hz => (mem_filter.mp hz).2))
    (pieces_pos d R).le)

end Expansion
end Gibbs.Recovery
