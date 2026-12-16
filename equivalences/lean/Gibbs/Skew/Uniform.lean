import Gibbs.Skew.Physical

/-! # All skew directions with one choice of constants -/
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

structure Rates (S : Setup F p q) where
  pull : ℝ
  push : ℝ
  positive : 0 < pull
  fromProduct : Contract.Good d (order d p q) S.A S.c push
  toProduct : Contract.Good d (demand d p q) S.A S.c pull

theorem uniform (S : Setup F p q) : Nonempty (Rates S) := by
  obtain ⟨c,_,m⟩ := Contract.constant d (order d p q) S.positive S.decay
  obtain ⟨u,e,t⟩ := Contract.constant d (demand d p q) S.positive S.decay
  exact ⟨⟨u,c,e,m,t⟩⟩

def Rates.cost (l : Rates S) :=
  constant S l.pull l.push * (Nearest.factor q*S.u*budget d)^2

theorem Rates.summed [Nonempty μ] [Nonempty κ] (b : Rates S) (w : step d ≤ q)
    (k : H ∈ F) (r : RealForm g) (h : unitVec (vec Y)) (l : (Y*Yᴴ).PosDef)
    (t₀ : Reduction.Ready w₀ U τ S.A S.c) (V : H.sites → Reduction.Joint H G)
    (a₀ : 0 ≤ a) (j : ∀ i, (V i)ᴴ = -V i)
    (e : ∀ i, V i*((reference H).mat ⊗ₖ τ.mat) = 0)
    (v : ∀ i, Tiny (plus G) i.val (demand d p q) a (V i)) :
    ∑ i, |valueAt H G τ f g Y (V i)| ≤ b.cost * a *
      Smear.totalCost w₀ (LocalError.prepared f g h t₀) := by
  refine (Finset.sum_le_sum (s := univ) (fun i _ ↦
    joint (f:=f) k r h l t₀ b.fromProduct b.toProduct (j i) (e i) (v i))).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (S.budget t₀ h w f g)
    (mul_nonneg (constant_nn _ b.positive.le _) a₀)).trans_eq ?_
  unfold Rates.cost
  ring

end Gibbs.Skew
