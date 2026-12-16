import Gibbs.FinitePatch.Cost

/-! # Expand the finite part in literal doubled row operators -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}
variable {B : Bins r ε} {a u z : ℝ}


abbrev base (d : ℕ) := Layout.data d
abbrev plus (G : Layout d) := (base d).pair G
abbrev double (G : Layout d) := (base d).pair (plus G)
abbrev Aug (H : Sample d) (G : Layout d) := Op (Block H × (plus G).V H.sites)
abbrev lift (H : Sample d) (G : Layout d) := leftOp (Block H) ((plus G).V H.sites)

def coeff (E : Aug H G) (t : ℝ) (y : H.sites) (a : Axis) (u : ℝ) : Aug H G :=
  (t:ℂ) • (E * lift H G (atSeed (first u) H y a)ᴴ)

def mainRow (B : Bins r ε) (H : Sample d) (G : Layout d)
    (y : H.sites) (a : Axis) (u : ℝ) : Aug H G :=
  lift H G (atSeed (last B u) H y a)

def expansion (B : Bins r ε) (E : Aug H G) (t : ℝ) (x : Site d) (s : ℕ) : Aug H G :=
  ∑ y ∈ window H x s, ∑ a : Axis, ∑ u ∈ B.points,
    coeff (H:=H) (G:=G) E t y a u * mainRow B H G y a u

lemma expand (B : Bins r ε) (E : Aug H G) (t : ℝ) (x : Site d) (s : ℕ) :
    expansion (H:=H) (G:=G) B E t x s = (t:ℂ) • (E * lift H G (finite B H x s)) := by
  simp only [expansion,coeff,mainRow,finite,map_sum,map_mul,Finset.mul_sum,Finset.smul_sum,
    Matrix.smul_mul,Matrix.mul_assoc]

end Gibbs.FinitePatch
