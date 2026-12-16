import Gibbs.Skew.Value

/-! # Self-adjointness of the common level -/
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

lemma herm {A : Op μ} (h : A.IsHermitian) (e : Op μ →⋆ₐ[ℂ] Op κ) :
    (e A).IsHermitian := by rw [IsHermitian,←embed_star,h.eq]

omit [Fintype μ] [DecidableEq μ] in
lemma real_scale {A : Op μ} (h : A.IsHermitian) (u : ℝ) :
    ((u:ℂ) • A).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,h.eq,Complex.star_def,Complex.conj_ofReal]

lemma level_herm (l : S.Valid t₀ h f g x ε X N) :
    (level H f Y X N).IsHermitian := by
  have k := Gibbs.Levels.herm (Shift.sum_pd l.left l.right.posSemidef)
  have m := herm (real_scale H.energy.hermitian (-1/2)) f
  exact (real_scale k (1/2)).sub (herm m (leftOp μ κ))

def loss (S : Setup F p q) (b ε : ℝ) := (1+S.price)*(b+√ε)

lemma value (k : H ∈ F) (r : RealForm g) [Nonempty μ] [Nonempty κ]
    (l : S.Valid t₀ h f g x ε X N) (a₀ : Tiny (plus G) i.val (order d p q) a V)
    (e : V*((reference H).mat ⊗ₖ τ.mat) = 0) :
    error (leftOp _ (G.V H.sites) (level H f Y X N))
      (vec Y ⊗ₖ τ.mat) (vec (Gradient.grad (field H f) Y) ⊗ₖ τ.mat)
      (frame H G f g V) ≤ a * width x i.val ^ (q+p+q) * loss S (S.profile t₀ h f g x) ε := by
  have j := S.profile_shape t₀ h f g
  have y := joint_value (f:=f) (g:=g) h t₀ (Moment.lower a₀ (enough d p q)) e
  have w := (j.near x i.val).trans (mul_le_mul (upgrade x i.val q p)
    (le_add_of_nonneg_right (sqrt_nonneg ε)) (j.nn x) (pow_pos (Weight.pos _ _) _).le)
  apply (add_le_add (y.trans (mul_le_mul_of_nonneg_left w (Moment.nonneg a₀)))
    (l.joint k r a₀ e)).trans_eq
  rw [LocalError.scaleAt,loss]
  ring

end Gibbs.Skew
