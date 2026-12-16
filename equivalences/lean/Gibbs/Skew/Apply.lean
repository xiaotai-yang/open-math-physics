import Gibbs.Skew.Level

/-! # Apply the two factors at the same logarithmic level -/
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

def exponent (p q : ℕ) := q+p+q

def demand (d p q : ℕ) := order d p q + (exponent p q + step d)

lemma at_level [Nonempty μ] [Nonempty κ] (k : H ∈ F) (r : RealForm g)
    (l : S.Valid t₀ h f g i.val ε X N) :
    Bound (plus G) (Λ:=H.sites) (frame H G f g) ((reference H).mat ⊗ₖ τ.mat)
      (leftOp _ (G.V H.sites) (level H f Y X N))
      (vec Y ⊗ₖ τ.mat) (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat)
      i.val (order d p q) (exponent p q) (loss S (S.profile t₀ h f g i.val) ε) := by
  intro y a Z b u
  exact value k r l (i:=y) (V:=Z) b u

lemma paid [Nonempty μ] [Nonempty κ] (k : H ∈ F) (r : RealForm g)
    (l : S.Valid t₀ h f g i.val ε X N)
    (m : Contract.Good d (order d p q) S.A S.c c)
    (u : Vᴴ = -V) (e : V*((reference H).mat ⊗ₖ τ.mat) = 0)
    (v : Tiny (plus G) i.val (demand d p q) a (back U V)) :
    2*|pair (frame H G f g V * (vec Y ⊗ₖ τ.mat))
        (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat)| ≤
      fee d (order d p q) (exponent p q) a c *
        loss S (S.profile t₀ h f g i.val) ε ^ 2 * budget d := by
  have d₀ := herm (level_herm l) (leftOp _ (G.V H.sites))
  have g := Direction.spreads (D:=plus G) (Λ:=H.sites) t₀.unit t₀.quasi t₀.coeff
  exact quadratic (W:=U) (v:=w₀) (A:=V) (i:=i) (at_level k r l) d₀ t₀.unit t₀.out u e v
    (fun y => m g y)

end Gibbs.Skew
