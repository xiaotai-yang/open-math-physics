import Gibbs.FirstOrder.Budget

/-! # The first-order theorem with a single choice of the two levels -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}
variable [Nonempty μ] [Nonempty κ] {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

theorem Setup.Valid.physical (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (r : RealForm g)
    (j : Tiny (Layout.data d) i.val (order d p q) a A) (u : A*(reference H).mat = 0) :
    matHsNorm (dev (level H f Y X N) (vec Y) (vec (Gradient.grad (field H f) Y))
      (tensorOp f g A)) ≤ S.price * a * scaleAt (S.profile t₀ h f g) (q+p+q) x ε i.val :=
  FirstOrder.physical l (S.generates k t₀).1 r S.coeff.le j u

theorem Setup.Valid.joint (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (r : RealForm g) {Z : Reduction.Joint H G}
    (j : Tiny (plus G) i.val (order d p q) a Z) (u : Z*((reference H).mat ⊗ₖ τ.mat) = 0) :
    matHsNorm (stress H G τ f g Y X N Z) ≤
      S.price * a * scaleAt (S.profile t₀ h f g) (q+p+q) x ε i.val :=
  FirstOrder.joint l (S.generates k t₀).2 t₀.aux r S.coeff.le j u

def Setup.comm (S : Setup F p q) := rate S.bins d p q S.K S.cutoff

lemma Setup.comm_pos (S : Setup F p q) : 0 < S.comm := rate_pos _ _ _ _ _ S.log

lemma Setup.Valid.commutator (l : S.Valid t₀ h f g x ε X N) {Z : Reduction.Joint H G}
    (k : Tiny (plus G) z (index d p q) a Z) :
    Axes.size (leftOp _ (G.V H.sites) (level H f Y X N)) (frame H G f g Z) ≤
      S.comm * width x z ^ (q+p) * a := by
  apply le_trans _ (joint_price l k)
  exact le_add_of_nonneg_left (norm_nonneg _)

end Gibbs.FirstOrder
