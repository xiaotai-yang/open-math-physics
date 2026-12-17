import Magnets.Cut.Quotient

/-! # From three-segment covariances to a derivative bound -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}

def Controlled (D : Energy (Bits Λ)) (s : Site 2 → ℝ) (x y : Λ) (W : Op (Bits Λ)) (K : ℝ) :=
  ∀ u v t : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ t → u+v+t = 1 →
    |response D.Z (D.power (-u)) (D.power (-v)) (D.power (-t))
      (plus s x) (minus s y) W| ≤ K

lemma combine (D : Energy (Bits Λ)) {u v t : ℝ} (e : u+v=t) :
    D.power (-u) * D.power (-v) = D.power (-t) := by rw [Energy.power_mul,← neg_add,e]

lemma flow_energy (D : Energy (Bits Λ)) (t : ℝ) : flow (-D.mat) t = D.power (-t) :=
  (power_neg D t).symm

theorem Controlled.rate (b : Controlled D s x y W K)
    (p : Fixed D.mat) (f : Fixed W) (q : W.IsHermitian) (h : t ∈ Set.Icc (0:ℝ) 1) :
    |changeRate (plus s x) (minus s y) (-D.mat) W t D.Z| ≤ K := by
  have l := h.1
  have u := sub_nonneg.mpr h.2
  have a : |diffL D.Z (flow (-D.mat) (1-t)) (flow (-D.mat) t)
      (plus s x) (minus s y) (variation (-D.mat) W (1-t))| ≤ K*(1-t) := by
    apply variation_bound _ u
    intro r e
    simp only [flow_energy]
    rw [← combine D (show r+(1-t-r)=1-t by ring),diffL_cyclic]
    exact b _ _ _ (sub_nonneg.mpr e.2) l e.1 (by ring)
  have c : |diffR D.Z (flow (-D.mat) (1-t)) (flow (-D.mat) t)
      (plus s x) (minus s y) (variation (-D.mat) W t)| ≤ K*t := by
    apply variation_bound _ l
    intro r e
    simp only [flow_energy]
    rw [← combine D (show r+(t-r)=t by ring),reflect (p.power _) (p.power _) (p.power _) f
      (D.power_star _) (D.power_star _) (D.power_star _) q]
    exact b _ _ _ e.1 u (sub_nonneg.mpr e.2) (by ring)
  unfold changeRate
  exact (abs_add_le _ _).trans ((add_le_add a c).trans_eq (by ring))

end Magnets.Lee
