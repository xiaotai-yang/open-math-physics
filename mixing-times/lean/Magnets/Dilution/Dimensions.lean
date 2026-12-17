import Magnets.Dilution.Easy
import Magnets.Planar.Threshold
import Magnets.Percolation.Line

/-!
# Small dimensions with explicit dilution windows

The two-dimensional column base needs only the one-sided inequality
1/2 ≤ pc 2. A one-dimensional base allows any retention below one.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {p K g : ℝ}

theorem axis_regime {l : Law} (u : 2 ≤ d) (z : 0 < p) (t : p < pc (directions l d))
    (r : Anisotropy) (k : AxisOrder.cold d ≤ K) (v : 0 ≤ g) (w : g ≤ AxisOrder.ratio d*K) :
    EasyRegime l d p r K g :=
  (easy_lower u z (t.le.trans (pc_le_one _)) k v w l r).regime u z.le t

theorem independent_square (z : 0 < p) (t : p < 1/2) (r : Anisotropy)
    (k : AxisOrder.cold 2 ≤ K) (v : 0 ≤ g) (w : g ≤ AxisOrder.ratio 2*K) :
    EasyRegime .iid 2 p r K g :=
  axis_regime (l:=.iid) (d:=2) le_rfl z (t.trans_le Planar.half_le_pc) r k v w

theorem columnar_square (z : 0 < p) (t : p < 1) (r : Anisotropy)
    (k : AxisOrder.cold 2 ≤ K) (v : 0 ≤ g) (w : g ≤ AxisOrder.ratio 2*K) :
    EasyRegime .column 2 p r K g :=
  axis_regime (l:=.column) (d:=2) le_rfl z (show p < pc 1 by rwa [pc_one]) r k v w

theorem columnar_cube (z : 0 < p) (t : p < 1/2) (r : Anisotropy)
    (k : AxisOrder.cold 3 ≤ K) (v : 0 ≤ g) (w : g ≤ AxisOrder.ratio 3*K) :
    EasyRegime .column 3 p r K g :=
  axis_regime (l:=.column) (d:=3) (by decide) z (t.trans_le Planar.half_le_pc) r k v w

end Magnets
