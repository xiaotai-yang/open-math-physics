import JointAreaLaws.Model

/-!
Uniform quantifiers for the three theorems. These are propositions, not axioms.
The space, cut, temperature and state are chosen *after* the upper-bound constants.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Real

def scale (b : ℝ) := min b (√b)

def decay (b c : ℝ) (r : ℕ) := (b / (1 + b)) ^ ⌈c * r⌉₊

def MutualInformationLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K : ℝ, 0 < K ∧
  ∀ (b : ℝ), 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
    (A : Λ.Region) (ρ : State Λ.Config),
  Λ.mi ρ A ≤ ρ.entropy H.σ + K * Λ.boundary A * scale b

def ConditionalInformationLaw : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
  ∀ (b : ℝ), 0 < b → ∀ (Λ : Box D d) (H : Λ.Local R b)
    (A C : Λ.Region) (r : ℕ), Disjoint A C → Λ.Gap A C r →
    ∀ ρ : State Λ.Config,
  Λ.cmi ρ A C ≤ ρ.entropy H.σ + M * Λ.boundary A * √(1+b) * decay b c r

def lineRate (b c : ℝ) := c * √b / (log (2+b)) ^ (3/2 : ℝ)

def planeRate (b c C p : ℝ) (a r : ℕ) :=
  c * a * √b / (log (2+b)) ^ p * exp (-C * r / b)

def LineExample (d R : ℕ) (b c : ℝ) : Prop :=
  ∃ (Λ : Box 1 d) (H : Λ.Local R b) (A : Λ.Region),
    Λ.boundary A = 1 ∧ lineRate b c ≤ Λ.mi H.σ A

def PlaneExample (d : ℕ) (b c C p l u : ℝ) (r : ℕ) : Prop :=
  ∃ (Λ : Box 2 d) (H : Λ.Local 1 b) (A Z : Λ.Region),
    Λ.Square A ∧ l * √b ≤ Λ.boundary A ∧ (Λ.boundary A : ℝ) ≤ u * √b ∧
    Disjoint A Z ∧ Λ.Gap A Z r ∧
    planeRate b c C p (Λ.boundary A) r ≤ Λ.cmi H.σ A Z

/-- Theorem 3. The constants in the two-sided comparison are uniform in r. -/
def MatchingLowerBounds : Prop :=
  ∃ (d R : ℕ) (c C p l u b₀ : ℝ),
    0 < d ∧ 0 < R ∧ 0 < c ∧ 0 < C ∧ 0 < p ∧ 0 < l ∧ 0 < u ∧ 0 < b₀ ∧
    ∀ b ≥ b₀, LineExample d R b c ∧ ∀ r : ℕ, 1 ≤ r → PlaneExample d b c C p l u r

/-- Appendix A, Eq. (110), with the actual distance recorded. -/
def SimultaneousPlane (d : ℕ) (b c C p l u : ℝ) (rMax : ℕ) : Prop :=
  ∃ (Λ : Box 2 d) (H : Λ.Local 1 b) (A : Λ.Region),
    Λ.Square A ∧ l * √b ≤ Λ.boundary A ∧ (Λ.boundary A : ℝ) ≤ u * √b ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ rMax →
    ∃ Z : Λ.Region, (∀ y, y ∈ Z ↔ ∀ x ∈ A, r ≤ Λ.distance x y) ∧
      Λ.Gap A Z r ∧ planeRate b c C p (Λ.boundary A) r ≤ Λ.cmi H.σ A Z

theorem SimultaneousPlane.specialize {d r rMax : ℕ} {b c C p l u : ℝ}
    (h : SimultaneousPlane d b c C p l u rMax) (hr : 1 ≤ r) (hle : r ≤ rMax) :
    PlaneExample d b c C p l u r := by
  obtain ⟨Λ,H,A,sq,lo,hi,all⟩ := h
  obtain ⟨Z,hZ,gap,lb⟩ := all r hr hle
  refine ⟨Λ,H,A,Z,sq,lo,hi,Finset.disjoint_left.mpr ?_,gap,lb⟩
  intro y hy hz
  have hdist := (hZ y).mp hz y hy
  have : Λ.distance y y = 0 := by simp [Box.distance, Nat.dist]
  omega

theorem equilibrium_mi (h : MutualInformationLaw) (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ≥ (1 : ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A : Λ.Region),
      Λ.mi H.σ A ≤ K * Λ.boundary A * √b := by
  obtain ⟨K,hK,bound⟩ := h D d R hR
  refine ⟨K,hK,?_⟩
  intro b hb Λ H A
  have e := bound b (by linarith) Λ H A H.σ
  rw [State.entropy_self, zero_add] at e
  exact e.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))

end JointAreaLaws
