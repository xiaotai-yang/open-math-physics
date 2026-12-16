import Gibbs.Skew.Limit

/-! # Quadratic control of an arbitrary localized skew direction with auxiliaries -/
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

def valueAt (H : Sample d) (G : Layout d) (τ : State (G.V H.sites))
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (V : Reduction.Joint H G) :=
  pair (frame H G f g V * (vec Y ⊗ₖ τ.mat)) (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat)

theorem joint [Nonempty μ] [Nonempty κ] (k : H ∈ F) (r : RealForm g)
    (h : unitVec (vec Y)) (l : (Y*Yᴴ).PosDef)
    (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : Contract.Good d (order d p q) S.A S.c c)
    (t : Contract.Good d (demand d p q) S.A S.c u)
    (j : Vᴴ = -V) (e : V*((reference H).mat ⊗ₖ τ.mat) = 0)
    (v : Tiny (plus G) i.val (demand d p q) a V) :
    |valueAt H G τ f g Y V| ≤ constant S u c * a * S.profile t₀ h f g i.val ^ 2 := by
  have b := t (Direction.pulls (D:=plus G) (Λ:=H.sites) t₀.unit t₀.quasi t₀.coeff) v
  have y (ε : ℝ) (s : 0 < ε) :
      2*|valueAt H G τ f g Y V| ≤ fee d (order d p q) (exponent p q) (a*u) c *
        loss S (S.profile t₀ h f g i.val) ε ^ 2 * budget d := by
    obtain ⟨X,N,z⟩ := S.levels t₀ h k f r s l i.val
    exact paid k r z m j e b
  exact (remove S y).trans_eq (by unfold constant fee factorCost;ring)

end Gibbs.Skew
