import Magnets.Rare.Time
import Magnets.Dilution.Combine

/-!
# Two-sided mixing times for the two easy-axis models

Both conclusions apply to XXZ and transverse-field Ising. The two
temperature constants depend on the dimension alone.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

theorem easy_lower (u : 2 ≤ d) (z : 0 < p) (w : p ≤ 1)
    (k : AxisOrder.cold d ≤ K) (g₀ : 0 ≤ g) (j : g ≤ AxisOrder.ratio d*K)
    (l : Law) (r : Anisotropy) : EasyLower l d p r K g := by
  obtain ⟨c,q,h⟩ := Rare.rare_lower u z w k g₀ j l
  exact ⟨c,q,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (volume_vanish (by omega : 0 < d) zero_lt_one)
    (Eventually.of_forall fun _ => chance_nn ⟨z.le,w⟩ _ _)
    ((h 1).mono fun _ m => m r)⟩

theorem diluted (l : Law) : Diluted l := by
  intro d u
  refine ⟨_,_,AxisOrder.cold_pos d,AxisOrder.ratio_pos d,?_⟩
  intro p z t r K g k g₀ j
  exact (easy_lower u z (t.le.trans (pc_le_one _)) k g₀.le j l r).regime u z.le t

/-- Row 2. For iid bonds the time is exp(Θ((log N)^((d−1)/d))). -/
theorem subcritical_easy_axis : SubcriticalEasyAxis := diluted .iid

/-- Row 3. Columnar disorder gives a time N^Θ(1). -/
theorem columnar_easy_axis : ColumnarEasyAxis := diluted .column

end Magnets
