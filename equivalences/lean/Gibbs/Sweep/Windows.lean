import Gibbs.Sweep.Assemble

/-! # A fixed choice of the maximum scale for the planar covering -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Screen

def Packing (R w b N L : ℕ) (p : ℝ) :=
  ∀ {Λ I U V : Region 2} {G : Site 2 → Prop} {t : ℕ},
    2*L ≤ t → V ⊆ hood Λ I (t+width R) \ hood Λ I t → V ⊆ U →
      (∀ x ∈ V, G x) → Tiling.Packed U V G (20*width R) b (3*w) N L p

theorem packing (R w b N : ℕ) (u : 0 < p) : ∃ L, Packing R w b N L p :=
  Tiling.layer b (3*w) N (width_pos R) u

lemma fit (E : Exterior H.sites (hood H.sites I (buffer R*r)))
    (t : Packing R w b N L p) (a : Allow R B τ η δ p θ) (j : 0 < η) (g : 0 < δ)
    (z : τ ≤ 1) (v : R ≤ w) (e : L ≤ r)
    (l : Screen.radius (factor R w) b L ≤ r) (o : n < r)
    (k : Selected H.target (changed H E)
      (discrepancy (Screen.radius (factor R w) b L) (changed H E) H.target)
      (level H.sites I R r n) (level H.sites I R r (n+1)) U R r w B θ η) :
    ∃ V D : Region 2, Layout H E U V D R (factor R w) b N L η δ ∧
      (V.card:ℝ) ≤ (4*B+1)*r ∧ (D.card:ℝ) ≤ 3*τ*r := by
  have h' := k.outer.trans (level_mono H.sites I R r o)
  have u := margin h' l
  have q : level H.sites I R r (n+1) = hood H.sites I (4*r+width R*n+width R) := by
    rw [level,mul_add,mul_one,add_assoc]
  refine assemble (A := 20*width R) a j g z v rfl q k (discrepancy_nonneg _ _ _) u ?_
  refine t (Λ := H.sites) (I := I) (show 2*L ≤ 4*r+width R*n by omega) ?_ candidate_inside (fun _ h => (mem_filter.mp h).2)
  rw [←q]
  exact candidate_subset

end Gibbs.Sweep
