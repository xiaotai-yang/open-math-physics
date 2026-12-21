import JointAreaLaws.Geometry
import JointAreaLaws.Information

/-!
The Hamiltonian in this file is K = β H, so the strength bound is b = β J.
Conversely K is itself a Hamiltonian at inverse temperature 1. This uses no
scaling assumption on the family of models. Real times are in units of β.
-/
noncomputable section
namespace JointAreaLaws

open Gibbs CkgGap Matrix Real Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace Box

variable {D d : ℕ} (Λ : Box D d)

def lift (A : Λ.Region) (X : Op (Λ.Basis A)) : Op Λ.Config :=
  (X ⊗ₖ (1 : Op (Λ.Basis Aᶜ))).submatrix (Λ.split A).symm (Λ.split A).symm

def Supported (A : Λ.Region) (X : Op Λ.Config) : Prop := ∃ L, X = Λ.lift A L

def Probe (k : ℕ) (X : Op Λ.Config) : Prop :=
  ‖X‖ ≤ 1 ∧ ∃ A : Λ.Region, A.card ≤ k ∧ Λ.Supported A X

def across (A : Λ.Region) (X : Op Λ.Config) : Op (Λ.Basis A × Λ.Basis Aᶜ) :=
  X.submatrix (Λ.split A) (Λ.split A)

def onCut (A : Λ.Region) (ρ : State Λ.Config) := ρ.relabel (Λ.split A)

def regionEntropy (ρ : State Λ.Config) (A : Λ.Region) := S (left (Λ.onCut A ρ))

def mi (ρ : State Λ.Config) (A : Λ.Region) := mutualInfo (Λ.onCut A ρ)

/-- A and C are disjoint. The buffer is B = (A ∪ C)ᶜ. -/
def cmi (ρ : State Λ.Config) (A C : Λ.Region) :=
  Λ.regionEntropy ρ Cᶜ + Λ.regionEntropy ρ Aᶜ - Λ.regionEntropy ρ (A ∪ C)ᶜ - S ρ

/-- A local Hamiltonian with a spectral frame for its dimensionless energy.
The frame is unrestricted within degenerate eigenspaces. -/
structure Local (R : ℕ) (b : ℝ) where
  E : Energy Λ.Config
  term : Λ.Region → Op Λ.Config
  total : E.mat = ∑ Z, term Z
  hermitian : ∀ Z, (term Z).IsHermitian
  support : ∀ Z, Λ.Supported Z (term Z)
  range : ∀ Z, term Z ≠ 0 → Λ.InRange Z R
  strength : ∀ x : Λ.Point, ∑ Z : Λ.Region with x ∈ Z, ‖term Z‖ ≤ b

namespace Local
variable {Λ} {R : ℕ} {b : ℝ} (H : Λ.Local R b)

abbrev σ := H.E.gibbs
def power (x : ℝ) := H.σ.eval (fun p => p ^ x)
def root := H.σ.eval Real.sqrt

/-- Time parameter s = t / β. Thus b |s| = J |t|. -/
def evolve (s : ℝ) (P : Op Λ.Config) :=
  NormedSpace.exp (((s : ℂ) * Complex.I) • H.E.mat) * P *
  NormedSpace.exp ((-(s : ℂ) * Complex.I) • H.E.mat)

def probeWord (s : ℝ) (P : Op Λ.Config) :=
  H.power (1/4) * H.evolve s P * H.power (1/4)

def otoc (s : ℝ) (V W : Op Λ.Config) : ℂ :=
  trace ((H.power (1/4) * V * H.power (1/4) * H.evolve s W) ^ 2)

def twoPoint (s : ℝ) (V W : Op Λ.Config) : ℂ :=
  trace (H.root * V * H.root * H.evolve s W)

theorem excess (ρ : State Λ.Config) :
    ρ.entropy H.σ = (ρ.mean H.E.mat - H.σ.mean H.E.mat).re - S ρ + S H.σ := by
  have h := H.E.entropy_formula H.σ
  change H.σ.entropy H.σ = _ at h
  rw [State.entropy_self] at h
  rw [Complex.sub_re, S, S, H.E.entropy_formula]
  linarith

end Local
end Box
end JointAreaLaws
