import Gibbs.Idle.Exposure

/-! # The only remaining input is a local unitary path with a specified endpoint -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}
variable {p q : ℕ} {a b c time : ℝ} {F : Family d} {Q : Region n}
open Weight

structure Gate (K : Sample n) (I : Region n) (p q : ℕ) (a b c time : ℝ) where
  incl : I ⊆ K.sites
  V : Op (Block K)
  unit : V ∈ unitary _
  path : Turn.Route K p q a c time V
  locality : Scatter.Local K unit p q b
  terminal : Sends incl unit

def Gates (F : Family d) (n p q : ℕ) (a b c time : ℝ) : Prop :=
  ∀ H ∈ F, ∃ (φ : Site d ↪ Site n) (_ : Metric φ) (Q : Region n) (u : IsCube Q),
    Nonempty (Gate (pack H φ u) (H.sites.map φ) p q a b c time)

lemma Gate.provides (w : Copy H K φ) (l : Gate K (H.sites.map φ) p q a b c time) :
    ∃ u : Rotated.Exchange K p q a b c time, Applies w u := by
  let u : Rotated.Exchange K p q a b c time :=
    ⟨l.V,l.unit,l.path,l.locality,extra K (H.sites.map φ),reset w⟩
  exact ⟨u,applies w u rfl l.terminal⟩

lemma exchanges (h : Gates F n p q a b c time) : Exchanges F n p q a b c time := by
  intro H k
  obtain ⟨φ,v,Q,u,⟨l⟩⟩ := h H k
  have w : Copy H (pack H φ u) φ := copy v l.incl u
  exact ⟨pack H φ u,⟨H,k,φ,v,Q,u,l.incl,rfl⟩,φ,w,Gate.provides w l⟩

theorem complete (h : Qualitative F) (m : Regular F) (l : Gates F n p q a b c time)
    (i : step n ≤ p+p) (s : step n ≤ q)
    (e : 0 ≤ a) (g : 0 ≤ b) (w : 0 ≤ c) (t : 0 ≤ time) : CompleteMLSI F :=
  Layer.complete h m (exchanges l) i s e g w t


end Gibbs.Idle

