import Gibbs.Skew.Apply

/-! # Remove the column regularizer without passing to a limit of the levels -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Detector
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {ρ : State ξ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {V : Reduction.Joint H G}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

open Filter Topology

lemma at_origin {f : ℝ → ℝ} (k : Continuous f) (e : ∀ ε > 0, a ≤ f ε) :
    a ≤ f 0 := by
  apply ge_of_tendsto ((k.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  exact eventually_mem_nhdsWithin.mono fun _ j => e _ j

lemma remove (S : Setup F p q) (h : ∀ ε > 0, 2*a ≤ b*loss S c ε ^ 2*budget d) :
    a ≤ b*(1+S.price)^2*budget d/2*c^2 := by
  have k : Continuous (fun ε => b*loss S c ε ^ 2*budget d) := by
    unfold loss
    fun_prop
  have y := at_origin k h
  simp only [loss,sqrt_zero,add_zero] at y
  linarith

def constant (S : Setup F p q) (u c : ℝ) :=
  fee d (order d p q) (exponent p q) u c * (1+S.price)^2 * budget d / 2

lemma constant_nn (S : Setup F p q) (m : 0 ≤ u) (c : ℝ) : 0 ≤ constant S u c := by
  have := fee_nn d (order d p q) (exponent p q) m c
  have := budget_pos d
  unfold constant
  positivity

end Gibbs.Skew
