import Gibbs.Blocks.Bill
import Gibbs.Planar.Exponential

/-! # The complete two-scale estimate for a bounded set of marks -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

open Filter

def Ready (a R : ℕ) (K c : ℝ) (s : ℕ) : Prop :=
  ∀ (Λ G : Region 2) (E : Finset (Region 2)), E ⊆ supports Λ →
    ∀ (q : Chart) (m L : Finset ℤ), q.Fits Λ G E m R (Planar.wide s) →
    m.card ≤ a → L.card ≤ a*Planar.window s → (∀ X ∈ E, q.along X ∈ L) →
    Affordable Λ G E R K c (area a R * (s:ℝ))

theorem ready {a : ℕ} (v : 0 < a) (R : ℕ) (p : 0 < K) (u : 0 < c) :
    ∀ᶠ s : ℕ in atTop, Ready a R K c s := by
  have j : 0 < coefficient a K := by unfold coefficient; positivity
  have e : (0:ℝ) < 1/8 := by norm_num
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop R,Planar.coarse 1 j u e,
    Planar.fine 1 j u e] with s h x y z Λ G E b q m L d r g l
  let w := Planar.wide s
  have k : s ≤ w := Planar.le_wide s
  have t : q.coarse E m w ⊆ E := processed_sub (empty_subset _)
  refine ⟨q.fine E m w s,processed_sub t,?_,_,
    hood_sub,?_,fun X k => d.final_cover b h k⟩
  · intro f i
    have H := d.coarse_cost (h.trans k) (x.trans k) i p l r g
    have A := d.fine_cost h x k i p r
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add A H).trans ?_)
    linarith only [y,z]
  · exact_mod_cast cover_size h r Λ R (Planar.wide s)

end Chart

end Gibbs.Blocks
