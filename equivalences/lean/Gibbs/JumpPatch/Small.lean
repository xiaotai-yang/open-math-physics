import Gibbs.JumpPatch.Chain
import Gibbs.JumpPatch.Reference

/-! # A quadratic bound with only physical rows on the right -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.JumpPatch
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}

open Direct Filter
variable {R k p : ℕ} {J C₀ e t : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)} {T₀ : State (G.V H.sites)}
  {W₀ : Op (Block H × G.V H.sites)} {O₀ : Op (Block H)}

open Sandwich GramLine


lemma framed (f : Direct.Frame w₀ W₀ (reference H) T₀ C c)
    (t₀ : Readout w₀ W₀ T₀ x O₀) (j : x ∈ H.sites)
    (b₀ : Bounds F R J) (u : H ∈ F) (y : DoubleAt F 2 6 s δ) (g : 0 ≤ δ)
    (m : Rows.minimum d R J 1 ≤ s) (o : 1 ≤ s) (v : 0 < C₀) :
    let t := height d R s J C₀ δ C c
    let L := Resolvent.low (patch H x s) t
    Cap (L * O₀ * L) (2 * budget d s δ C c) := by
  have l := comparison H.energy_mat (b₀.range H u) (b₀.incident H u)
    b₀.nonneg (boxAt H.sites x s) (spanAt d R s J C₀)
  have z := raise l (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (box_card _ _ _))
    (mul_nonneg (by norm_num) (offset_nonneg _ _)))
  have h := (exp_pos _).trans_le (Resolvent.budget_floor d s g f.coeff c)
  exact suppress (f.compare t₀ j b₀ u y m) z (psd _ _) h.le
    (Resolvent.scale_pos d R s J g f.coeff c).le (mul_div_cancel₀ _ h.ne')
    (good d R b₀.nonneg o v f.coeff g c)

def errorAt (w : Vacuum ((Layout.data d).pair G)) (H : Sample d)
    (W : Op (Block H × G.V H.sites)) (x : Site d) (s : ℕ) (t : ℝ) :
    Joint (Layout.data d) G H.sites :=
  error w W x s (Resolvent.low (patch H x s) t)

end Gibbs.JumpPatch
