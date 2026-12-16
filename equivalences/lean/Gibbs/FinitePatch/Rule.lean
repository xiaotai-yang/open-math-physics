import Gibbs.Binning.Entropy
import Gibbs.Moment.Shift

/-! # A common localization estimate for a family of seed operators -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FinitePatch
open Parent Rows Binning Register Purity Alignment Double Remote Direct Sandwich CompactChange

variable {d R n m s k p : ℕ} {J K c C ε δ t r b : ℝ} {F : Family d} {H : Sample d}
  {Λ I S : Region d} {x y : Site d} {V : Interaction d} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {W : Op (Block H × G.V H.sites)}
  {T : State (G.V H.sites)} {M : Op (Block H)}


abbrev Seed := ∀ {μ : Type} [Fintype μ] [DecidableEq μ],
  Energy μ → Op μ → Op (μ × μ)

def Stable (X : Seed) (r C : ℝ) :=
  ∀ {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
    {f : Op μ →⋆ₐ[ℂ] Op κ} {b : ℝ}, Pair f D P G Q r b →
      ‖both f (X D P) - X G Q‖ ≤ C*b

def atSeed (X : Seed) (M : Sample d) (x : M.sites) (a : Axis) : Op (Block M) :=
  X M.energy (onsite M.sites (x,a))

lemma locate {X : Seed} (l : Movement d R J K) (u : 0 < K) (h : Bounds F R J)
    (i : H ∈ F) (v : Stable X (width d R J) C) (x : H.sites) (a : Axis) :
    Moment.Tail (Layout.data d) x.val (2*R) (C*K) (radiusRate d R J) (atSeed X H x a) := by
  intro n p
  let S := each H.sites (2*n) x.val
  have g : S ⊆ H.sites := hood_sub
  have j : x.val ∈ S := in_each.mpr ⟨x.property,near_self _ _⟩
  let z : S := ⟨x.val,j⟩
  have m := Movement.restrict (M:=H) (S:=S) (n:=n) l u h.nonneg (h.range H i) (h.incident H i) g z a
    (show hood H.sites {z.val} (n+R+R) ⊆ S from hood_mono (show n+R+R ≤ 2*n by omega))
  let A : Op ((Layout.data d).V S) := X (H.piece g) (onsite S (z,a))
  have e := v m
  rw [←mul_assoc C K] at e
  exact ⟨_,Local.at (Layout.data d) g A,e⟩

end Gibbs.FinitePatch
