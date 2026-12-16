import Gibbs.Sweep.Bounds

/-! # A geometric layout from one bound on the total patch discrepancy -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
def Cut (H : Sample 2) (I : Region 2) (R r A b N L : ℕ) (B τ η δ : ℝ)
    (E : Exterior H.sites (hood H.sites I (buffer R*r))) :=
  ∃ U V D : Region 2, hood H.sites I (4*r) ⊆ U ∧ U ⊆ hood H.sites I (buffer R*r) ∧
    Screen.Layout H E U V D R A b N L η δ ∧
    (V.card:ℝ) ≤ (4*B+1)*r ∧ (D.card:ℝ) ≤ 3*τ*r

theorem cut (t : Packing R w b N L p) (h : Allow R (area a R) τ η δ p θ)
    (k : Blocks R w a J θ) (v : R ≤ w) (j : 0 < η) (g : 0 < δ) (z : τ ≤ 1)
    (x : RangeOn H.sites H.D R) (m : Incident H.sites H.D J)
    (y : 0 < r) (d : w ≤ r) (e : L ≤ r) (l : Screen.radius (factor R w) b L ≤ r)
    (n : I.Nonempty) (s : Small I (a*r)) (E : Exterior H.sites (hood H.sites I (buffer R*r)))
    (u : ∑ i ∈ level H.sites I R r r,
      discrepancy (Screen.radius (factor R w) b L) (changed H E) H.target i ≤ θ*r^2) :
    Cut H I R r (factor R w) b N L (area a R) τ η δ E := by
  obtain ⟨i,f,U,q⟩ := selection _ (discrepancy_nonneg _ _ _) H.faithful
    (State.onAlgebra_faithful (E.energy H.energy).faithful _) y v d j
    (area_pos a R) h.small (terminal R n s y H.sites) (k E d n s x m) u
  obtain ⟨V,D,P,b₁,b₂⟩ := fit E t h j g z v e l f q
  have y' := q.outer.trans (level_mono H.sites I R r f)
  have r₁ := (half H.sites I R r).trans (hood_mono (Nat.div_le_self _ 2))
  exact ⟨U,V,D,(inner H.sites I R r i).trans q.inner,y'.trans r₁,P,b₁,b₂⟩

end Gibbs.Sweep
