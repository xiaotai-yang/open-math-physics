import Gibbs.Sweep.Price

/-! # From a geometric cut to an extension on the separating shell -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Contraction

theorem budget (g : Screen.Criterion F R J τ η δ a b N)
    (m : H ∈ F) (u : 0 < τ) (l : 0 ≤ J) (s : rate R J B * τ ≤ ε/2)
    (k : 2 ≤ ε/2 * r)
    (t : ∀ E : Exterior H.sites (hood H.sites I (buffer R*r)), Cut H I R r a b N L B τ η δ E) :
    Separation.Budget H I r (buffer R*r) ε := by
  intro E
  obtain ⟨U,V,D,i,v,y,h,d⟩ := t E
  obtain ⟨σ,q,c⟩ := g m v hood_sub y
  refine ⟨σ,q.smaller (annulus_sub.trans i),?_⟩
  have x := (c.trans (price_bound l u.le h d)).trans
    (mul_le_mul_of_nonneg_right s (Nat.cast_nonneg r))
  linarith only [x,k]

open Filter

/-- The aspect ratio is arbitrary and fixed. No spatial decay in a
perturbed sample is assumed by this implication. -/
theorem shell (h : Crossing.MeanAgreement F) (u : Gibbs.Bounds F R J) (k : Clusters F)
    (a : ℕ) (v : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ I ⊆ H.sites, I.Nonempty → Small I (a*r) →
      Separation.Budget H I r (buffer R*r) ε := by
  have m := area_pos a R
  obtain ⟨τ,p,l,j⟩ := accuracy R u.nonneg m v
  obtain ⟨η,δ,z,o,y⟩ := Screen.criterion u k p
  obtain ⟨q,θ,g⟩ := allow R m p z o
  obtain ⟨w,f,-,c⟩ := blocks R a u.nonneg g.small
  obtain ⟨b,N,-,-,d⟩ := y (factor R w)
  obtain ⟨L,t⟩ := packing R w b N g.frac
  obtain ⟨M,u₁⟩ := exists_nat_gt (2/(ε/2))
  filter_upwards [layouts h u a t g c f z o l,eventually_ge_atTop M]
    with r u₂ s H v' I i n b'
  exact budget d v' p u.nonneg j
    ((div_le_iff₀' (by positivity : 0 < ε/2)).mp (u₁.le.trans (Nat.cast_le.mpr s)))
    (u₂ H v' I i n b')

end Gibbs.Sweep
