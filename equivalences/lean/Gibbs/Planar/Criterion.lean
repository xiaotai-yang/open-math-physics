import Gibbs.Planar.Budget
import Gibbs.Planar.Residual
import Gibbs.Upgrade.Theorem

/-! # A cofinal sequence of slowly contracting shells suffices -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

open Filter
variable {d R r s n j α k : ℕ} {F : Family d} {J K C c γ ε : ℝ}

theorem from_shells (b : Bounds F R J) (p : 0 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop,
      Shells F (Scale.need d) (window k) (slack k) (turns k) (reserve (C*k))) :
    Boundary F := by
  obtain ⟨N,ε,_,_,e,f⟩ := single_radius_boundary d R b.nonneg
  obtain ⟨K,c,u,v,w⟩ := iteration b
  have a : 0 < ε/4 := by positivity
  obtain ⟨k,t,g,x,y,z⟩ := (h.and ((eventually_ge_atTop R).and
    ((eventually_ge_atTop N).and ((residual p a).and
    (budget d (Scale.need d) u v a))))).exists
  apply (f F b).mpr
  refine ⟨window k,x.trans (le_window k),?_⟩
  have j := reserve_small (show 0 ≤ C*(k:ℝ) by positivity)
  exact (w _ _ _ _ _ (g.trans (le_slack k)) (reserve_pos _).le (by linarith) t).relax
    (by linarith only [y,z])

end Gibbs.Planar
