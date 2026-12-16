import Gibbs.Conditioning.Measurement
import Gibbs.Static.Clustering

/-!
# A common obstruction to spatial and dynamical bounds

It is enough to find arbitrarily distant one-site tests, the second a
positive contraction, with nonvanishing covariance. Boundary insensitivity
itself rules this out, without assuming the one-radius theorem.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace Gibbs
variable {d R : ℕ} {F : Family d}

def PairMix (F : Family d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∀ S ∈ F, ∀ (x y : Site d)
    (i : {x} ⊆ S.sites) (j : {y} ⊆ S.sites), Apart r {x} {y} →
    ∀ (A : Op (Bits ({x}:Region d))) (B : Op (Bits ({y}:Region d))),
    ‖A‖ ≤ 1 → ‖B‖ ≤ 1 → B.PosSemidef →
      ‖covariance S.target (localOp i A) (localOp j B)‖ ≤ ε

theorem Clusters.pairMix (h : Clusters F) : PairMix F := by
  obtain ⟨C,c,hC,hc,k⟩ := h
  intro ε hε
  obtain ⟨r,p⟩ := exp_eventually_small hC hc hε
  refine ⟨r,?_⟩
  intro S m x y i j e A B a b _
  have u := k S m _ _ i j (singleton_nonempty _) (singleton_nonempty _) r e A B
  rw [card_singleton,card_singleton,Nat.cast_one,mul_one,mul_one] at u
  exact u.trans ((mul_le_of_le_one_right (by positivity) b).trans
    ((mul_le_of_le_one_right (by positivity) a).trans (p r le_rfl)))

lemma Sample.unchanged (S : Sample d) {δ : ℝ} (h : 0 ≤ δ) (r : ℕ) :
    S ∈ perturb {S} r δ := by
  have v : HermitianOn S.sites 0 := fun _ _ => isHermitian_zero
  refine ⟨S,rfl,0,v,?_,?_,?_⟩
  · exact fun X _ t => (t rfl).elim
  · intro x _
    simpa using h
  · simp [Sample.change]

lemma subset_perturb (F : Family d) {δ : ℝ} (h : 0 ≤ δ) (r : ℕ) :
    F ⊆ perturb F r δ :=
  fun S hs => perturb_mono (Set.singleton_subset_iff.mpr hs) (S.unchanged h r)

theorem Robust.clusters (b : Robust F) : Clusters F := by
  obtain ⟨δ,p,q⟩ := b 0
  exact q.weaken (subset_perturb F p.le _)

lemma Exterior.none_covariance {Λ Q : Region d} (D : Energy (Bits Λ)) (m : ℕ)
    (A B : Op (Bits Λ)) :
    covariance ((none Λ Q m).energy D).gibbs (leftOp _ (Bath m) A) (leftOp _ (Bath m) B) =
      covariance D.gibbs A B := by
  erw [covariance,← map_mul (leftOp (Bits Λ) (Bath m)) A B]
  change (none Λ Q m).value D (A*B) -
    (none Λ Q m).value D A * (none Λ Q m).value D B = _
  simp only [none_value,covariance]

theorem Boundary.pairMix (h : Boundary F) (b : Regular F) : PairMix F := by
  obtain ⟨R,J,w⟩ := b
  obtain ⟨C,c,hC,hc,k⟩ := h.measure w 0
  intro ε hε
  obtain ⟨N,p⟩ := exp_eventually_small hC hc hε
  let r := max N R
  refine ⟨3*r,?_⟩
  intro S m x y i j e A B a g v
  have small : Small {x} (0*r) := by
    intro s u t z
    rw [mem_singleton.mp u,mem_singleton.mp z]
    exact near_self _ _
  let Q := hood S.sites {x} (3*r)
  let f := leftOp S.Space (Bath 0)
  have z : (f (localOp j B)).PosSemidef :=
    (onFactor_psd (split j) v).kronecker PosSemidef.one
  have l : ‖f (localOp j B)‖ ≤ 1 := (embed_norm f _).trans ((localOp_norm j B).trans g)
  have o : Outside Q (f (localOp j B)) := by
    have t : Disjoint {y} Q := Finset.disjoint_left.mpr fun _ u =>
      (mem_sdiff.mp (right_outside j e le_rfl u)).2
    intro u O
    exact (localOp_disjoint j u t B O).map f
  have s := k r (le_max_right _ _) S m {x} i (singleton_nonempty _) small
    (Exterior.none S.sites Q 0) (f (localOp j B)) z l o A
  change ‖covariance ((Exterior.none S.sites Q 0).energy S.energy).gibbs
    (leftOp _ (Bath 0) (localOp i A)) (leftOp _ (Bath 0) (localOp j B))‖ ≤ _ at s
  rw [Exterior.none_covariance] at s
  exact s.trans ((mul_le_of_le_one_right (by positivity) a).trans (p r (le_max_left _ _)))

end Gibbs
