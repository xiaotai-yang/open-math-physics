import Gibbs.Idle.Blocks

/-! # The endpoint hypothesis reduces to an observable support statement -/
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

theorem exposed (w : Copy H K φ) (s : Sends w.incl v)
    (l : Triple.turn v (reference K).mat = (reference K).mat)
    (b : All K (H.sites.map φ) R) (m : (Lift.physical R).Marginal σ) :
    Scatter.Exposed K (extra K (H.sites.map φ)) (Lift.physical (Turn.rotate v R)) σ := by
  refine reduce w.incl (R:=K.target.prod σ) (T:=Lift.physical (Turn.rotate v R)) ?_
  intro A B
  have a : (Lift.physical (Turn.rotate v ((reference K).prod σ))).mean
      (localOp w.incl A ⊗ₖ B) = (K.target.prod σ).mean (localOp w.incl A ⊗ₖ B) := by
    rw [Lift.physical,State.onAlgebra_mean]
    exact Turn.after_rotation l σ (localOp w.incl A ⊗ₖ B)
  rw [←a,read,read]
  exact (joint w b m (s A) B).symm

theorem applies {p q : ℕ} {a b c time : ℝ} (w : Copy H K φ)
    (u : Rotated.Exchange K p q a b c time)
    (i : u.I = extra K (H.sites.map φ)) (s : Sends w.incl u.unit) :
    Applies w u := by
  intro κ _ _ ρ σ m Ξ y t h
  letI := σ.has_index
  have n := ((Synthesis.doubled K).reproduces (y.map t h.1)).marginal K.unital
    (Layer.marginal _ m)
  have p := (Rotated.terminal u.route u.unit).fixed
  rw [i]
  exact exposed w s p (fun _ g => passes w g y h.1) n


end Gibbs.Idle
