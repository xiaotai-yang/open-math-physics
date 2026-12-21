import ThermalSeparability.Basic
import JointAreaLaws.Reflected

/-!
# Statements

The dimensionless statements are proved in Information.lean, TimeZero.lean,
StripInformation.lean, Canonical.lean and Separation.lean. Theorems.lean
returns to the original Hamiltonian and inverse temperature. Every spatial
constant is chosen before the temperature, box, Hamiltonian and regions.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

section Tests
variable {U E F V : Type} [Fintype U] [Fintype E] [Fintype F] [Fintype V]
  [DecidableEq U] [DecidableEq E] [DecidableEq F] [DecidableEq V]

/-- Transpose the first laboratory only, in the chosen basis. -/
def pt (Z : Op (U × V)) : Op (U × V) :=
  Matrix.of fun a b => Z (b.1,a.2) (a.1,b.2)

def Admissible (M : Op (U × V)) : Prop :=
  M.IsHermitian ∧ ‖M‖ ≤ 1 ∧ ‖pt M‖ ≤ 1

/-- The inequality in the PPT measurement norm, on a specified pair. -/
def PPTClose (X Y : Op (U × V)) (ε : ℝ) : Prop :=
  ∀ M : Op (U × V), Admissible M → (trace (M * (X - Y))).re ≤ ε

def PPTApprox (ρ : State (U × V)) (ε : ℝ) : Prop :=
  ∃ γ : State (U × V), Separable γ.mat ∧ PPTClose ρ.mat γ.mat ε

def groupPairs (U E F V : Type) : (U × V) × (E × F) ≃ (U × E) × (F × V) where
  toFun p := ((p.1.1,p.2.1),(p.2.2,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.1.2,p.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

def increase (ρ : State ((U × E) × (F × V))) : ℝ :=
  mutualInfo ρ - mutualInfo (right (ρ.relabel (groupPairs U E F V)))

/-- Lemma 4, Eq. (11), without constraints on the comparison marginals. -/
def InformationIncreaseLaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (U E F V : Type) [Fintype U] [Fintype E] [Fintype F] [Fintype V]
    [DecidableEq U] [DecidableEq E] [DecidableEq F] [DecidableEq V]
    (ρ : State ((U × E) × (F × V))),
    PPTApprox (left (ρ.relabel (groupPairs U E F V))) (K * increase ρ ^ (1/3 : ℝ))
end Tests

section Canonical
variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

/-- Row indices retained in the purification are A, Ā, B̄.
Column indices to be traced are B, G, Ḡ. -/
def retain (X : Op ((A × B) × G)) : Matrix (A × (A × B)) ((B × G) × G) ℂ :=
  Matrix.of fun i j => X ((i.1,j.1.1),j.1.2) (i.2,j.2)

/-- In the smaller purification only the physical B is traced out. -/
def retainSmall (X : Op (A × B)) : Matrix (A × (A × B)) B ℂ :=
  Matrix.of fun i j => X (i.1,j) i.2

def canonicalDifference (ρ : State ((A × B) × G)) : Op (A × (A × B)) :=
  let U := retain (ρ.eval sqrt)
  let V := retainSmall ((left ρ).eval sqrt)
  U * Uᴴ - V * Vᴴ

def kms (ρ : State ((A × B) × G)) : ℝ := trNorm (canonicalDifference ρ)

def ungroup (ρ : State ((A × B) × G)) := ρ.relabel (Equiv.prodAssoc A B G).symm

def conditional (ρ : State ((A × B) × G)) :=
  S (left ρ) + S (right (ungroup ρ)) - S (right (left ρ)) - S ρ

def smallerInfo (ρ : State ((A × B) × G)) :=
  min (mutualInfo (ungroup ρ)) (mutualInfo ρ)

def TimeZeroLaw : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (A B G : Type) [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (ρ : State ((A × B) × G)), ρ.Faithful →
    kms ρ ≤ K * (conditional ρ * smallerInfo ρ) ^ (1/4 : ℝ)

def kmsValue (ρ : State A) (M : Op A) : ℝ :=
  (trace (ρ.eval sqrt * Mᴴ * ρ.eval sqrt * M)).re

def kmsLoss (ρ : State ((A × B) × G)) (M : Op A) : ℝ :=
  kmsValue (left ρ) (M ⊗ₖ (1 : Op B)) -
    kmsValue ρ ((M ⊗ₖ (1 : Op B)) ⊗ₖ (1 : Op G))
end Canonical

variable {D d : ℕ} (Λ : Box D d)

def endSplit {A G : Λ.Region} (dis : Disjoint A G) :
    (Λ.Basis A × Λ.Basis (Gᶜ \ A)) × Λ.Basis G ≃ Λ.Config :=
  let h : A ⊆ Gᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp dis hx)
  let p := Λ.partition (show A ∪ (Gᶜ \ A) = Gᶜ from union_sdiff_of_subset h)
    (disjoint_sdiff_self_right)
  (p.prodCongr (Equiv.refl _)).trans ((Equiv.prodComm _ _).trans (Λ.split G))

def ends (ρ : State Λ.Config) {A G : Λ.Region} (dis : Disjoint A G) :=
  ρ.relabel (endSplit Λ dis)

/-- A strip is a Lipschitz level function. Only the intervening levels are counted. -/
structure Strip (A C : Λ.Region) (l p : ℕ) where
  level : Λ.Point → ℕ
  lip : ∀ x y, level x ≤ level y + Λ.distance x y
  start : ∀ x ∈ A, level x = 0
  stop : ∀ y ∈ C, l < level y
  width : ∀ i, 1 ≤ i → i ≤ l → (univ.filter fun x => level x = i).card ≤ p

/-- Section 5. The ends of this estimate fill their respective segments. -/
def StripInformationLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
    ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region)
      (l p : ℕ) (P : Strip Λ A C l p), 1 ≤ l →
      A = univ.filter (fun x => P.level x = 0) →
      C = univ.filter (fun x => l < P.level x) →
      Λ.cmi H.σ A C ≤ K*b*p/(1+l)

/-- Theorem 2, Eq. (3). -/
def CanonicalLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ b ≥ (1 : ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A G : Λ.Region)
      (r : ℕ) (dis : Disjoint A G), Λ.Gap A G r →
      kms (ends Λ H.σ dis) ≤ min 2 (K * √(area Λ A G) * exp (-c*r/b))

def ratio (b c : ℝ) (r : ℕ) := (b/(1+b)) ^ (c*r : ℝ)

/-- Theorem 1, Eq. (1). This includes βJ = 0. -/
def SeparationLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ b ≥ (0 : ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region)
      (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      Approx (joint Λ H.σ dis) (min 2 (K * √(area Λ A C) * ratio b c r))

/-- The low-temperature estimate with the square-root boundary factor. -/
def LowTemperatureLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ b ≥ (1 : ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region)
      (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      Approx (joint Λ H.σ dis) (K * √(area Λ A C) * exp (-c*r/b))

end ThermalSeparability
