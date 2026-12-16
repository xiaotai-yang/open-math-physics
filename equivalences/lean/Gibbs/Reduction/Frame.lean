import Gibbs.Contract.Identity
import Gibbs.FinitePatch.Uniform

/-! # Read all coefficients in product coordinates -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reduction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning

variable {d n m s k p : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {L : H.sites → Axis → ℝ → Aug H G} {Z : Aug H G}


abbrev Joint (H : Sample d) (G : Layout d) := Op (Block H × G.V H.sites)

abbrev Ready (w : Vacuum (plus G)) (W : Joint H G)
    (T : State (G.V H.sites)) (C c : ℝ) := Direct.Frame w W (reference H) T C c

def push (f : Ready w W T C c) : Aug H G →ₗ[ℂ] Joint H G :=
  Contract.read (pure_purification H.target) f.unit

def translated (W : Joint H G) (A : Op (Block H)) : Joint H G :=
  back W (leftOp (Block H) (G.V H.sites) A)

def input (W : Joint H G) (T : State (G.V H.sites)) (Y : Op (Block H)) : Joint H G :=
  back W (Y ⊗ₖ T.mat)

def point (H : Sample d) (w : Vacuum (plus G)) (x : Site d) : Joint H G :=
  miss w H.sites {x}

def vacuum (H : Sample d) (w : Vacuum (plus G)) : Joint H G :=
  (w.state H.sites).mat

lemma read_test (f : Ready w W T C c) (x : Site d) :
    push f (FinitePatch.test w W x) = point H w x :=
  Contract.probe _ f.unit _

lemma read_row (f : Ready w W T C c) (A : Aug H G) (y : H.sites) (j : Axis) (u : ℝ) :
    push f (A * mainRow B H G y j u) =
      push f A * translated W (atSeed (last B u) H y j) :=
  Contract.letter _ f.unit _ _

lemma read_zero (f : Ready w W T C c)
    (h : Z * start w (reference H).mat = 0) :
    push f Z * vacuum H w = 0 :=
  Contract.vanish (pure_purification H.target) f.unit f.out h

end Gibbs.Reduction
