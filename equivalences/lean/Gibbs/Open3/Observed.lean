import Gibbs.Open3.Input
import Gibbs.Open3.SpinSum

/-! # Measurements on a perturbed open cut -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}
variable {S U : Slab d} {T : ℕ} {P C : Region d} {c : Scales d} {β : ℂ}
namespace Slab
variable {L : Energy (Bits U.sites)} {G₀ : Region d → Op (Bits U.sites)}
  {H₁ H₂ : Op (Bits U.sites)}

structure Observed (U S : Slab d) (C : Region d) (n : ℕ) (c : Scales d)
    (L : Energy (Bits U.sites)) (G₀ : Region d → Op (Bits U.sites)) : Prop where
  cols : Columns G₀
  mean : ∀ H : Op (Bits U.sites),
    let J := U.realBath S.edges (S.family C) n c
    J.raw (watch c.δ G₀ H) = L.gibbs.mean H * J.raw (watch c.δ G₀ 1)

lemma observe (l : Layout S T n C) (u : Within U S)
    {D' W : Interaction d}
    (e : D' = S.potential (S.family C) c 0 0)
    (v : HermitianOn U.sites W)
    (z : L.mat = total U.sites D' + total U.sites W)
    (a : Expansion U.sites D' W 2 (density c) G₀) :
    Observed U S C n c L (pay (Bicolor.price d 2 (limitCost c))⁻¹ (columns (total U.sites D') G₀)) := by
  subst D'
  have b := real_base (S := S) (P := S.family C) (c := c) U.cube_sites
  refine ⟨discounted b a v,fun H => ?_⟩
  let G := pay (Bicolor.price d 2 (limitCost c))⁻¹ (columns (total U.sites (S.potential (S.family C) c 0 0)) G₀)
  have t := measured_mean (p := c.δ) (b := (Bicolor.price d 2 (limitCost c))⁻¹) b
    u.potential_eq a v L z H
  let f := U.value S.edges (S.family C ∩ U.sites) (S.side S.edges ∩ U.sites) c 0 0
  change spinSum f (watch c.δ G H) = L.gibbs.mean H * spinSum f (watch c.δ G 1) at t
  rw [l.cut_sum u,l.cut_sum u,mul_left_comm (L.gibbs.mean H)] at t
  exact mul_left_cancel₀ (U.cutFactor_ne S.edges (S.family C) c) t

lemma observe_cut (v : Instance c.e c.α S n C) (u : Within U S)
    (a : Available d r (limitCost c) (density c) ε ρ)
    {W : Interaction d} (f : HermitianOn U.sites W) (k : RangeOn U.sites W 0)
    (l : Incident U.sites W (2*ε))
    (h : HermitianOn U.sites V) (i : RangeOn U.sites V r) (j : Incident U.sites V ρ)
    (z : L.mat = total U.sites (S.potential (S.family C) c 0 0) +
      total U.sites (W + V)) :
    ∃ G, Observed U S C n c L G := by
  obtain ⟨box,g⟩ := cover U.cube_sites 2
  have b := real_base (S := S) (P := S.family C) (c := c) U.cube_sites
  have m := a (background b) g k l i j
  exact ⟨_,observe v.layout u rfl (f.add h) z (m.real b.herm)⟩

namespace Observed
variable (o : Observed U S C n c L G₀)
include o

lemma tested : Tested c (watch c.δ G₀ 1) :=
  ⟨o.cols.simple _,fun _ j s => o.cols.bound c.pos.le j s⟩

lemma distant (v : Instance c.e c.α S n C) (u : Within U S)
    (i : X ⊆ U.sites) (j : Y ⊆ U.sites)
    (x : X.Nonempty) (y : Y.Nonempty) (k : 50 ≤ r) (l : Apart r X Y)
    (f : Supported X H₁) (t : Supported Y H₂) (h : ‖H₁‖ ≤ 1) (b : ‖H₂‖ ≤ 1) :
    ‖covariance L.gibbs H₁ H₂‖ ≤ prefactor (Bath.radius c.e.T) * X.card * Y.card *
      Real.exp (-decay (Bath.radius c.e.T)*r) := by
  have m : ‖H₁*H₂‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) b)
  have a : Apart 50 X Y := fun _ p _ q w => l _ p _ q (w.mono k)
  exact v.cut_mixing u o.tested (fun _ _ _ => watch_positive c.pos.le _ _ _)
    (o.cols.test _ i f h) (o.cols.test _ j t b) (column_joint o.cols.spread i j f t a c.δ)
    (fun _ _ _ => measured_dom _ _ m _ _) x y k l (o.mean _) (o.mean _) (o.mean _)

theorem covariance_estimate (v : Instance c.e c.α S n C) (u : Within U S)
    (i : X ⊆ U.sites) (j : Y ⊆ U.sites)
    (x : X.Nonempty) (y : Y.Nonempty) (l : Apart r X Y)
    (f : Supported X H₁) (t : Supported Y H₂) :
    ‖covariance L.gibbs H₁ H₂‖ ≤ prefactor (Bath.radius c.e.T) * X.card * Y.card *
      Real.exp (-decay (Bath.radius c.e.T)*r) * ‖H₁‖ * ‖H₂‖ := by
  rcases le_total r 50 with k|k
  · exact (covariance_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (prefactor_near x y k _) (norm_nonneg _)) (norm_nonneg _))
  exact Bicolor.extend L.gibbs f t (fun _ _ => o.distant v u i j x y k l)

end Observed
end Slab
end Gibbs.Open3
