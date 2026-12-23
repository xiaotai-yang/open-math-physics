import LocalExpectations.DigitAlgebra
import LocalExpectations.BranchDecay

/-!
# Gates that depend on the input bits

A branch vector is an ordered product of gates on a blank word, and every gate is a function of the input bits near
it. This file fixes the form of such a family of gates.

* `GateFam`: a gate for every input `x`, on a set of sites that does not depend on `x`. For a fixed `x` the support
  of the gate can be smaller than this set. The operator and its inverse have digit norm at most `A`, and the low
  digits change them by at most `ε`.
* `LayerFam`: layers of such families. For every input the actual supports in one layer are disjoint.
* `LayerFam.colours`: a layer can be sorted into classes with disjoint sets of sites.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

variable {L : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- **A gate that depends on the input bits near it.** -/
structure GateFam (𝒳 : Bits L) (pos : W → Site L) (q d : ℕ) (A ε : ℝ) where
  gate : 𝒳.Cfg → Gate W q
  /-- The sites of the gate. The bits at these sites determine the gate. -/
  sites : Finset (Site L)
  diam : DiamLE sites d
  supp : ∀ x, (gate x).supp ⊆ spinsAt pos sites
  loc : ∀ x x', 𝒳.AgreeOn sites x x' → gate x = gate x'
  digits_op : ∀ u, digitNorm 𝒳.R (fun y => (gate (u, y)).op) ≤ A
  digits_inv : ∀ u, digitNorm 𝒳.R (fun y => (gate (u, y)).inv) ≤ A
  low_op : ∀ u, digitNorm 𝒳.R (fun y => (gate (u, y)).op - (gate (u, fun _ => false)).op) ≤ ε
  low_inv : ∀ u, digitNorm 𝒳.R (fun y => (gate (u, y)).inv - (gate (u, fun _ => false)).inv) ≤ ε

namespace GateFam
variable {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

/-- Weaker bounds. -/
def mono (g : GateFam 𝒳 pos q d A ε) {d' : ℕ} {A' ε' : ℝ} (hd : d ≤ d') (hA : A ≤ A') (hε : ε ≤ ε') :
    GateFam 𝒳 pos q d' A' ε' where
  gate := g.gate
  sites := g.sites
  diam := g.diam.mono hd
  supp := g.supp
  loc := g.loc
  digits_op u := (g.digits_op u).trans hA
  digits_inv u := (g.digits_inv u).trans hA
  low_op u := (g.low_op u).trans hε
  low_inv u := (g.low_inv u).trans hε

/-- A gate that is read from a table: it depends only on the bits `I` at its sites. -/
def ofTable (g : (𝒳.I → Bool) → Gate W q) (S : Finset (Site L)) (hd : DiamLE S d)
    (hs : ∀ u, (g u).supp ⊆ spinsAt pos S) (hl : ∀ u u', (∀ i, 𝒳.posI i ∈ S → u i = u' i) → g u = g u')
    (hA : ∀ u, ‖(g u).op‖ ≤ A ∧ ‖(g u).inv‖ ≤ A) (hε : 0 ≤ ε) : GateFam 𝒳 pos q d A ε where
  gate x := g x.1
  sites := S
  diam := hd
  supp x := hs x.1
  loc x x' h := hl _ _ h.1
  digits_op u := (digitNorm_const (R := 𝒳.R) (g u).op).le.trans (hA u).1
  digits_inv u := (digitNorm_const (R := 𝒳.R) (g u).inv).le.trans (hA u).2
  low_op u := by simp only [sub_self]; rw [digitNorm_const, norm_zero]; exact hε
  low_inv u := by simp only [sub_self]; rw [digitNorm_const, norm_zero]; exact hε

theorem norm_op_le (g : GateFam 𝒳 pos q d A ε) (x : 𝒳.Cfg) : ‖(g.gate x).op‖ ≤ A :=
  (norm_le_digitNorm 𝒳.one_le_R (fun y => (g.gate (x.1, y)).op) x.2).trans (g.digits_op x.1)

theorem norm_inv_le (g : GateFam 𝒳 pos q d A ε) (x : 𝒳.Cfg) : ‖(g.gate x).inv‖ ≤ A :=
  (norm_le_digitNorm 𝒳.one_le_R (fun y => (g.gate (x.1, y)).inv) x.2).trans (g.digits_inv x.1)

end GateFam

/-- The gates of a list of families at one input. -/
def gatesAt {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ} (l : List (GateFam 𝒳 pos q d A ε)) (x : 𝒳.Cfg) :
    List (Gate W q) := l.map fun g => g.gate x

/-- **Layers of gates that depend on the input.** The numbers bound the diameters in every layer. For every input
the supports in a layer are disjoint, but the sets of sites of the families may overlap. -/
structure LayerFam (𝒳 : Bits L) (pos : W → Site L) (q d : ℕ) (A ε : ℝ) where
  layers : List (ℕ × List (GateFam 𝒳 pos q d A ε))
  diam : ∀ p ∈ layers, ∀ g ∈ p.2, DiamLE g.sites p.1
  disjoint : ∀ p ∈ layers, ∀ x, DisjointLayer (gatesAt p.2 x)

namespace LayerFam
variable {𝒳 : Bits L} {pos : W → Site L} {q d : ℕ} {A ε : ℝ}

/-- All families, the last acting first. -/
def all (F : LayerFam 𝒳 pos q d A ε) : List (GateFam 𝒳 pos q d A ε) := (F.layers.map Prod.snd).flatten

/-- The vector prepared from the blank word at the input `x`. -/
def vec [NeZero q] (F : LayerFam 𝒳 pos q d A ε) (x : 𝒳.Cfg) : Word W q → ℂ :=
  gprod (gatesAt F.all x) *ᵥ Pi.single 0 1

end LayerFam

end LocalExpectations
