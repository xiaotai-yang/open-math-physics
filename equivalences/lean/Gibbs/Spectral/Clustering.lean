import Gibbs.Spectral.KMS
import Gibbs.Spectral.Pair
import Gibbs.Spectral.Volume

/-!
# Uniform spectral gap implies ordinary exponential clustering

Only one of the two support sizes is needed. The distant observable can
occupy the whole exterior, and the first support can be disconnected.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {F : Family d}

lemma Regular.discrepancy (b : Regular F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ F, ∀ (X Y : Region d)
      (x : X ⊆ S.sites) (y : Y ⊆ S.sites), X.Nonempty → ∀ r : ℕ,
      Apart r X Y → ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖S.energy.discrepancy (localOp x A) (localOp y B)‖ ≤
        C * X.card * exp (-c*r) * ‖A‖ * ‖B‖ := by
  obtain ⟨R,J,h⟩ := b
  obtain ⟨K,q,hK,hq,k⟩ := h.discrepancy_at
  obtain ⟨C,c,hC,hc,m⟩ := reduce_buffer d R hK hq
  refine ⟨C,c,hC,hc,?_⟩
  intro S hS X Y x y n r e A B
  rw [mul_assoc _ ‖A‖ ‖B‖]
  refine m X.card (hood S.sites X r).card (‖A‖*‖B‖)
    ‖S.energy.discrepancy (localOp x A) (localOp y B)‖ r (Nat.one_le_cast.mpr n.card_pos) (Nat.cast_nonneg _)
    (vol_hood S.sites X r) (by positivity) ?_ ?_
  · rw [← mul_assoc]
    refine (S.energy.discrepancy_bound (localOp x A) (localOp y B)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (localOp_norm x A) zero_le_two)
      (localOp_norm y B) (norm_nonneg _) (by positivity)
  intro s u
  rw [← mul_assoc _ ‖A‖ ‖B‖]
  exact k S hS X Y x y n r s u e A B

lemma Energy.symmetric_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)
    (A B : Op ι) : D.symmetric A B = D.symmetric B A := by
  rw [symmetric,symmetric,Matrix.mul_assoc (D.root * A),Matrix.mul_assoc (D.root * B),
    trace_mul_comm (D.root*A)]

def OneSidedClusters (F : Family d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S ∈ F, ∀ (X Y : Region d) (hx : X ⊆ S.sites) (hy : Y ⊆ S.sites),
    X.Nonempty → Y.Nonempty → ∀ r : ℕ, Apart r X Y →
    ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖covariance S.target (localOp hx A) (localOp hy B)‖ ≤
        C * X.card * exp (-c*r) * ‖A‖ * ‖B‖

theorem Gap.one_sided (g : Gap F) (b : Regular F) : OneSidedClusters F := by
  obtain ⟨C,c,hC,hc,p⟩ := b.discrepancy
  obtain ⟨K,q,hK,hq,l⟩ := g.kms_clusters b
  refine ⟨C+K,min c q,by positivity,lt_min hc hq,?_⟩
  intro S hs X Y x y n j r e A B
  have z := l S hs Y X y x j n r e.symm B A
  rw [S.energy.symmetric_comm,mul_comm (S.target.mean (localOp y B)),
    mul_right_comm _ ‖B‖] at z
  have u := p S hs X Y x y n r e A B
  change ‖S.target.mean (localOp x A * localOp y B) -
    S.energy.symmetric (localOp y B) (localOp x A)‖ ≤ _ at u
  rw [covariance]
  have t₀ := norm_sub_le_norm_sub_add_norm_sub (S.target.mean (localOp x A * localOp y B))
    (S.energy.symmetric (localOp y B) (localOp x A))
    (S.target.mean (localOp x A) * S.target.mean (localOp y B))
  refine t₀.trans ((add_le_add u z).trans ?_)
  simp only [add_mul]
  have t := exp_weaken (min_le_left c q) (Nat.cast_nonneg r)
  have a := exp_weaken (min_le_right c q) (Nat.cast_nonneg r)
  gcongr

theorem OneSidedClusters.clusters (p : OneSidedClusters F) : Clusters F := by
  obtain ⟨C,c,hC,hc,m⟩ := p
  refine ⟨C,c,hC,hc,?_⟩
  intro S hS X Y x y n j r e A B
  apply (m S hS X Y x y n j r e A B).trans
  have w : C * X.card ≤ C * X.card * Y.card :=
    le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr j.card_pos)
  gcongr

theorem Gap.clusters (g : Gap F) (b : Regular F) : Clusters F :=
  (g.one_sided b).clusters

end Gibbs
