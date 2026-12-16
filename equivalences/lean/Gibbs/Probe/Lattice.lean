import Gibbs.Probe.Fixed

/-! # The unnormalized Gibbs test in preparation coordinates -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W Z : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {M : Sample d} {V₀ : Interaction d}
  {w : Vacuum (D.pair G)} {U₀ : Op (D.V Λ × G.V Λ)}
variable {Ω : Op (Patch.Rep Λ × G.V Λ)}
  {v : Vacuum ((Layout.data d).pair G)} {H₀ : Op (Bits Λ)}

abbrev space (G : Layout d) (Λ : Region d) := (Layout.data d).V Λ × (Layout.data d).V Λ × G.V Λ
abbrev reg (G : Layout d) := (Layout.data d).pair G
abbrev counted (G : Layout d) (Λ : Region d) := input (Layout.data d) G Λ

def produced (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s) :
    State (Patch.Rep Λ × G.V Λ) := (v.state Λ).conjBy h.unit

lemma on_unit (h : Range (reg G) (Λ := Λ) Ω s) :
    counted G Λ Ω ∈ unitary (Op (space G Λ)) :=
  Recovery.map_unitary (counted G Λ) h.unit

def observe (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (H : Op (Bits Λ)) : Op (space G Λ) →L[ℂ] ℂ :=
  test H (produced v h) (on_unit h)

lemma insert_gate (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (H : Op (Bits Λ)) (z : Site d) (X : Op (space G Λ)) :
    observe v h H (X * gate v h z) = observe v h H X ∧
    observe v h H (gate v h z * X) = observe v h H X := by
  have u := prepares v h.unit (hood_sub : hood Λ {z} (2*s) ⊆ Λ)
  rw [gate,checkAt,release_eq]
  exact fixed H (on_unit h) u.1 u.2 X

lemma empty (v : Vacuum (reg G)) (h : Range (reg G) (Λ := Λ) Ω s)
    (k : partition H₀ = 0) (X : Op (space G Λ)) (p : Fixed (counted G Λ) X) :
    observe v h H₀ X = 0 := by
  apply no_data _ _ _ k
  erw [turn_apply,act_idle (on_unit h) (p _).symm]
  intro A
  exact (show Commute X (data (Patch.Rep Λ) (G.V Λ) A) from by rw [←on_data]; exact p _)

end Gibbs.Probe
