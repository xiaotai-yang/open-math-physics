import Gibbs.Reach.Size

/-! # Drift moments from open restrictions -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

def drift : Seed := fun D P => Synthesis.driftOp D P

lemma drifts (h : Bounds F R J) (p : ℕ) :
    ∃ C > 0, ∀ {H : Sample d}, H ∈ F → ∀ (x : H.sites) (a : Axis),
      Tiny (Layout.data d) x.val p C (atSeed drift H x a) := by
  obtain ⟨K,u,l⟩ := movement d R h.nonneg
  let r := width d R J
  have o := cost_nonneg r
  obtain ⟨C,c,k⟩ := Moment.bounded d p (2*R) (mul_nonneg o u.le)
    (radiusRate_pos d R J) o
  refine ⟨C,c,?_⟩
  intro H i x a
  refine k ?_ ?_
  swap
  · exact drift_bound (seed_decay H.energy_mat (h.range _ i)
      (h.incident _ i) h.nonneg (x,a)) (width_pos _ _ h.nonneg)
      (onsite_hermitian _ _) (onsite_norm _ _).le
  intro n s
  let S := each H.sites (2*n) x.val
  have g : S ⊆ H.sites := hood_sub
  have j : x.val ∈ S := in_each.mpr ⟨x.property,near_self _ _⟩
  let z : S := ⟨x.val,j⟩
  have m := Movement.restrict (M:=H) (S:=S) (n:=n) l u h.nonneg (h.range H i) (h.incident H i) g z a
    (show hood H.sites {z.val} (n+R+R) ⊆ S from hood_mono (show n+R+R ≤ 2*n by omega))
  let A : Op ((Layout.data d).V S) := Synthesis.driftOp (H.piece g) (onsite S (z,a))
  have e := drift_change m (onsite_norm _ _).le (onsite_norm _ _).le
  rw [←mul_assoc] at e
  exact ⟨_,Local.at (Layout.data d) g A,e⟩


end Gibbs.Reach
