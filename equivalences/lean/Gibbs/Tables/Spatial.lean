import Gibbs.Static.Exterior
import Gibbs.Tables.Dynamics

/-!
# Spatial hypotheses

The test and perturbation supports are arbitrary finite sets. Natural-number
aspects are cofinal among finite real aspects. Integer distances are measured
with the maximum metric. Apart r X Y means dist(X,Y) > r.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {F G : Family d}

def BoundaryAt (F : Family d) (a r : ℕ) (δ : ℝ) : Prop :=
  ∀ S ∈ F, ∀ (I : Region d) (h : I ⊆ S.sites), I.Nonempty → Small I (a*r) →
    InsensitiveAt S I h r δ

def Qualitative (F : Family d) : Prop :=
  ∀ (a : ℕ) (δ : ℝ), 0 < δ → ∃ r₀ : ℕ, ∀ r ≥ r₀, BoundaryAt F a r δ

def Boundary (F : Family d) : Prop :=
  ∀ a : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ r : ℕ, BoundaryAt F a r (C * exp (-c*r))

/-- The stronger estimate with no aspect constraint used for general clusters. -/
def AllSizes (F : Family d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S ∈ F, ∀ (I : Region d) (h : I ⊆ S.sites), I.Nonempty → ∀ r : ℕ,
      InsensitiveAt S I h r (C * (1 + I.card) * exp (-c*r))

def covariance {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : State ι) (A B : Op ι) :=
  τ.mean (A*B) - τ.mean A * τ.mean B

def Clusters (F : Family d) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S ∈ F, ∀ (X Y : Region d) (hx : X ⊆ S.sites) (hy : Y ⊆ S.sites),
    X.Nonempty → Y.Nonempty → ∀ r : ℕ, Apart r X Y →
    ∀ (A : Op (Bits X)) (B : Op (Bits Y)),
      ‖covariance S.target (localOp hx A) (localOp hy B)‖ ≤
        C * X.card * Y.card * exp (-c*r) * ‖A‖ * ‖B‖

def Robust (F : Family d) : Prop :=
  ∀ R : ℕ, ∃ δ : ℝ, 0 < δ ∧ Clusters (perturb F R δ)

/-- Complex perturbations have no self-adjointness restriction. No arbitrary
real exterior field is imposed in this condition. -/
def ZeroFree (F : Family d) : Prop :=
  ∀ R : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ F, ∀ V : Interaction d,
    RangeOn S.sites V R → Incident S.sites V δ →
      partition (S.energy.mat + total S.sites V) ≠ 0

lemma BoundaryAt.relax {a r : ℕ} {δ ε : ℝ} (b : BoundaryAt F a r δ)
    (h : δ ≤ ε) : BoundaryAt F a r ε :=
  fun S hs I hi hn hd => (b S hs I hi hn hd).relax le_rfl h

lemma BoundaryAt.weaken {a r : ℕ} {δ : ℝ} (b : BoundaryAt F a r δ) (h : G ⊆ F) :
    BoundaryAt G a r δ := fun S hs => b S (h hs)

lemma Boundary.weaken (b : Boundary F) (h : G ⊆ F) : Boundary G := by
  intro a
  obtain ⟨C,c,hC,hc,k⟩ := b a
  exact ⟨C,c,hC,hc,fun r => (k r).weaken h⟩

lemma AllSizes.weaken (b : AllSizes F) (h : G ⊆ F) : AllSizes G := by
  obtain ⟨C,c,hC,hc,k⟩ := b
  exact ⟨C,c,hC,hc,fun S hs => k S (h hs)⟩

lemma perturb_mono {R : ℕ} {δ : ℝ} (h : G ⊆ F) : perturb G R δ ⊆ perturb F R δ := by
  rintro T ⟨S,u,v⟩
  exact ⟨S,h u,v⟩

lemma Clusters.weaken (b : Clusters F) (h : G ⊆ F) : Clusters G := by
  obtain ⟨C,c,hC,hc,k⟩ := b
  exact ⟨C,c,hC,hc,fun S hs => k S (h hs)⟩

lemma Robust.weaken (b : Robust F) (h : G ⊆ F) : Robust G := by
  intro R
  obtain ⟨δ,p,k⟩ := b R
  exact ⟨δ,p,k.weaken (perturb_mono h)⟩

lemma ZeroFree.weaken (b : ZeroFree F) (h : G ⊆ F) : ZeroFree G := by
  intro R
  obtain ⟨δ,p,k⟩ := b R
  exact ⟨δ,p,fun S hs => k S (h hs)⟩

end Gibbs
