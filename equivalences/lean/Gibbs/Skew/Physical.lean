import Gibbs.Skew.Joint

/-! # The skew estimate directly in the physical coordinates -/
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

def work (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (A : Op (Block H)) :=
  pair (tensorOp f g A * vec Y) (vec (Gradient.grad (field H f) Y))

lemma release (a : Alignment.Pure τ) (A : Op (Block H))
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) :
    valueAt H G τ f g Y (Direction.attach H G A) = work H f g Y A := by
  rw [valueAt,frame,Direction.attach,extend_left,FirstOrder.left,aux a]
  rfl

theorem physical [Nonempty μ] [Nonempty κ] (k : H ∈ F) (r : RealForm g)
    (h : unitVec (vec Y)) (l : (Y*Yᴴ).PosDef)
    (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : Contract.Good d (order d p q) S.A S.c c)
    (t : Contract.Good d (demand d p q) S.A S.c u)
    (j : Aᴴ = -A) (e : A*(reference H).mat = 0)
    (v : Tiny (Layout.data d) i.val (demand d p q) a A) :
    |work H f g Y A| ≤ constant S u c * a * S.profile t₀ h f g i.val ^ 2 := by
  have n : (Direction.attach H G A)ᴴ = -Direction.attach H G A := by
    rw [Direction.attach,←embed_star,j,map_neg]
  rw [←release t₀.aux]
  exact joint k r h l t₀ m t n (Direction.extended e G τ) (Moment.left G v)

end Gibbs.Skew
