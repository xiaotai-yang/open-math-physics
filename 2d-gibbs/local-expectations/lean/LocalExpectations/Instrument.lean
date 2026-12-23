import LocalExpectations.Dilation
import LocalExpectations.BoundaryCost

/-!
# Steps that write labels

A measurement with local labels is a list of steps on registers. This file contains the definition that the
construction in Section 4.3 has to supply. The labels are the letters on a set `Fl` of registers, the flags.

* `FlagStep`: a local isometry that writes its outcome on its own digits, a set of flags that were blank. It
  only reads the other flags, and every outcome has a probability at least `κ`, whatever the state is.
* `Instrument`: a bounded number of rounds of such steps with disjoint regions of bounded diameter, such that
  every flag is written by exactly one step.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-- **A step that writes labels.** The set `Fl` contains all flags. -/
structure FlagStep (W : Type*) [Fintype W] [DecidableEq W] (q : ℕ) [NeZero q] (Fl : Finset W) (κ : ℝ) extends
    IsoStep W q where
  /-- The flags that this step writes. -/
  digits : Finset W
  digits_subset : digits ⊆ blank
  digits_flags : digits ⊆ Fl
  /-- The step only reads the flags of the other steps. -/
  reads : ∀ f ∈ Fl, f ∉ digits → ∀ a : Word W q, Commute X (letterProj {f} a)
  /-- Every outcome has a probability at least `κ`. -/
  lower : ∀ a : Word W q, (κ : ℂ) • blankProj blank ≤
    (letterProj digits a * (X * blankProj blank))ᴴ * (letterProj digits a * (X * blankProj blank))

/-- **A local instrument**: rounds of steps, the last round first. The steps of one round have disjoint regions
of diameter at most `r`, the blank registers of a step are not used before, and the flags are divided among the
steps. -/
structure Instrument (W : Type*) [Fintype W] [DecidableEq W] (q : ℕ) [NeZero q] {L : ℕ} (pos : W → Site L)
    (Fl : Finset W) (κ : ℝ) (r : ℕ) where
  /-- The rounds, in the order of the operator product. -/
  rounds : List (List (FlagStep W q Fl κ))
  disjoint : ∀ l ∈ rounds, l.Pairwise fun p p' => Disjoint p.region p'.region
  diam : ∀ l ∈ rounds, ∀ p ∈ l, ∀ x ∈ p.region, ∀ y ∈ p.region, Site.dist (pos x) (pos y) ≤ r
  fresh : Fresh (rounds.flatten.map FlagStep.toIsoStep)
  digits_disjoint : rounds.flatten.Pairwise fun p p' => Disjoint p.digits p'.digits
  cover : ∀ f ∈ Fl, ∃ p ∈ rounds.flatten, f ∈ p.digits

namespace Instrument
variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q] {L : ℕ} {pos : W → Site L} {Fl : Finset W}
  {κ : ℝ} {r : ℕ} (𝒮 : Instrument W q pos Fl κ r)

/-- The product of all steps, the last step on the left. -/
def op : Op W q := isoProd (𝒮.rounds.flatten.map FlagStep.toIsoStep)

/-- The registers that are blank at the start of some step. -/
def blanks : Finset W := (𝒮.rounds.flatten.map FlagStep.toIsoStep).foldr (fun p B => p.blank ∪ B) ∅

/-- The part of a vector in which the flags show the word `z`. -/
def outcome (ψ : Word W q → ℂ) (z : Word W q) : Word W q → ℂ := letterProj Fl z *ᵥ (𝒮.op *ᵥ ψ)

end Instrument

end LocalExpectations
